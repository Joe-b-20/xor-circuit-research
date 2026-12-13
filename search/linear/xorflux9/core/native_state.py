"""Glue between the engine and the native value-set kernel (``native/``).

The native kernel is a C++ port of ``core/valueset.py`` (contract E1 in V9-ARCHITECTURE.md:
same observables, same RNG consumption).  This module

* loads it: ``load(n_inputs) -> (module or None, reason)`` picks the narrowest width
  (``_xfnative_w1`` up to 64 inputs, ``_w2`` up to 128, ``_w4`` up to 256), builds missing or
  stale modules with ``native/build.py`` when allowed, and refuses a module whose embedded
  source hash does not match the sources next to it;
* chooses the backend: ``choose_backend(target, settings)`` from the ``engine.backend`` knob
  (auto | native | python) and the ``XORFLUX9_BACKEND`` environment variable (it overrides
  ``auto`` only: ``XORFLUX9_BACKEND=python`` forces the Python kernel for a whole test run);
* runs moves on a native chain state: ``propose_on(move, ctx)`` calls the move's native body
  when ``native/moves_registry.cpp`` has one, else the bridge (``bridge_propose``): the Python
  move runs on a Python ``ValueSet`` rebuilt from the native state's values and its net edits
  are applied to the native state inside a native journal;
* gives Python-only code a Python state: ``python_state(state)``.

Environment:
  ``XORFLUX9_BACKEND``      python | native | auto: overrides ``engine.backend = auto``
  ``XORFLUX9_NATIVE_BUILD`` 0: never build modules on demand (default: build when stale,
                            except inside a frozen campaign copy, which is never rebuilt)
  ``XORFLUX9_NATIVE_MOVES`` all (default) | none | comma list: which native move bodies run
                            (the others go through the bridge)
"""
import importlib.util
import os
import sys

from ..moves.base import MoveContext, Proposal

NATIVE_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'native')
MAX_INPUTS = 256
BACKENDS = ('auto', 'native', 'python')

_modules = {}          # width -> module
_failures = {}         # width -> reason
_built = False


def width_for(n_inputs):
    """64-bit words per mask for ``n_inputs`` inputs (1, 2 or 4), or None above 256."""
    if n_inputs <= 64:
        return 1
    if n_inputs <= 128:
        return 2
    if n_inputs <= 256:
        return 4
    return None


def _frozen():
    """True inside a frozen campaign copy (``<run>/source/xorflux9``): never rebuilt."""
    package = os.path.dirname(NATIVE_DIR)
    source = os.path.dirname(package)
    return (os.path.basename(source) == 'source'
            and os.path.exists(os.path.join(os.path.dirname(source), 'source.tar.gz')))


def _build_module():
    spec = importlib.util.spec_from_file_location('_xorflux9_native_build',
                                                  os.path.join(NATIVE_DIR, 'build.py'))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def load(n_inputs, build=None):
    """``(module, reason)`` for ``n_inputs`` inputs; module None when unavailable (reason
    says why).  ``build`` (default: allowed unless ``XORFLUX9_NATIVE_BUILD=0`` or frozen)
    builds missing or stale modules first."""
    global _built
    width = width_for(n_inputs)
    if width is None:
        return None, 'n_inputs = %d > %d' % (n_inputs, MAX_INPUTS)
    if width in _modules:
        return _modules[width], 'loaded'
    if width in _failures:
        return None, _failures[width]
    try:
        builder = _build_module()
    except (OSError, ImportError, SyntaxError) as e:
        _failures[width] = 'native/build.py unavailable: %s' % e
        return None, _failures[width]
    path = builder.module_path(width)
    if build is None:
        build = os.environ.get('XORFLUX9_NATIVE_BUILD', '1') != '0' and not _frozen()
    if not builder.is_current(width):
        if build and not _built:
            _built = True
            builder.ensure_built()
        if not os.path.exists(path):
            _failures[width] = 'module not built (%s)' % os.path.basename(path)
            return None, _failures[width]
        if not builder.is_current(width):
            _failures[width] = 'stale build: %s does not match the native sources' % (
                os.path.basename(path))
            return None, _failures[width]
    name = builder.module_name(width)
    try:
        spec = importlib.util.spec_from_file_location(name, path)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
    except (ImportError, OSError) as e:
        _failures[width] = 'import failed: %s' % e
        return None, _failures[width]
    sys.modules[name] = mod
    _modules[width] = mod
    return mod, 'loaded'


def is_native(state):
    """True for a native kernel state."""
    return type(state).__module__.startswith('_xfnative_w')


# ---------------------------------------------------------------------------------- backend
def choose_backend(target, settings):
    """``(backend, module or None, reason)`` for a chain state of ``target``.

    ``engine.backend``: ``python`` always the Python kernel; ``native`` the native kernel or a
    RuntimeError saying why not; ``auto`` (default) native when the module loads, the target
    has no ``timing`` entry (``core.timed.TimedValueSet`` has no native port) and n <= 256.
    ``XORFLUX9_BACKEND`` overrides ``auto``.
    """
    try:
        knob = settings['engine.backend']
    except KeyError:
        knob = 'auto'
    env = os.environ.get('XORFLUX9_BACKEND', '').strip().lower()
    mode = knob
    origin = 'engine.backend'
    if knob == 'auto' and env:
        if env not in BACKENDS:
            raise ValueError('XORFLUX9_BACKEND must be one of %s, not %r' % (BACKENDS, env))
        mode, origin = env, 'XORFLUX9_BACKEND'
    if mode == 'python':
        return 'python', None, '%s = python' % origin
    timing = (getattr(target, 'meta', None) or {}).get('timing')
    why = None
    module = None
    if timing:
        why = 'the target has a timing entry (no native TimedValueSet)'
    else:
        module, why = load(target.n_inputs)
    if module is None:
        if mode == 'native':
            raise RuntimeError('engine.backend = native, but the native kernel is unavailable: %s'
                               % why)
        return 'python', None, 'auto: %s' % why
    return 'native', module, '%s = %s, %s' % (origin, mode, os.path.basename(module.__file__))


# ---------------------------------------------------------------------------------- states
def python_state(state, cap=..., pairsums=False):
    """A Python ``ValueSet`` with the values (and level-1 restriction) of ``state``; ``state``
    itself when it already is one.  ``cap`` defaults to the state's cap."""
    if not is_native(state):
        return state
    from .valueset import ValueSet
    st = ValueSet(state.n, state.rows, state.values(), cap=state.cap if cap is ... else cap,
                  pairsums=pairsums)
    if state.l1allow is not None:
        st.restrict_level1(state.l1allow)
    return st


# ---------------------------------------------------------------------------------- moves
def _native_moves_allowed(name):
    sel = os.environ.get('XORFLUX9_NATIVE_MOVES', 'all').strip()
    if sel in ('', 'all'):
        return True
    if sel == 'none':
        return False
    return name in {s.strip() for s in sel.split(',')}


def move_params(settings, objective, target):
    """The configuration a native move factory receives (see native/moves.hpp ``Params``)."""
    values = dict(getattr(settings, 'values', None) or {})
    obj = {'kind': getattr(objective, 'kind', None),
           'depth_cap': getattr(objective, 'depth_cap', None),
           'gate_limit': getattr(objective, 'gate_limit', None),
           'soft_depth_slack': getattr(objective, 'soft_depth_slack', 0)}
    cap = getattr(objective, 'search_cap', None)
    if callable(cap):
        cap = cap()
    obj['search_cap'] = cap
    tgt = {'name': getattr(target, 'name', None), 'n_inputs': getattr(target, 'n_inputs', None),
           'rows': list(getattr(target, 'rows', ()) or ())}
    clean = {}
    for k, v in values.items():
        if v is None or isinstance(v, (bool, int, float, str)):
            clean[k] = v
        elif isinstance(v, (list, tuple)) and all(
                x is None or isinstance(x, (bool, int, float, str)) for x in v):
            clean[k] = list(v)
    return {'settings': clean, 'objective': obj, 'target': tgt}


class NativeMoveBody:
    """A configured native body bound to one Python move instance (its memory lives here)."""
    __slots__ = ('name', 'handle')

    def __init__(self, module, name, params):
        self.name = name
        self.handle = module.configure(name, params)


def native_body(move, state, ctx):
    """The move's native body for ``state``'s module, configured once per move, or None."""
    module = sys.modules.get(type(state).__module__)
    if module is None or not module.has_move(move.name) or not _native_moves_allowed(move.name):
        return None
    body = getattr(move, '_xf_native_body', None)
    if body is None or body[0] is not module:
        params = move_params(ctx.settings, ctx.objective, ctx.target)
        body = (module, NativeMoveBody(module, move.name, params))
        body[1].handle.load_memory(move.state())      # the Python memory so far (resume, replay)
        try:
            move._xf_native_body = body
        except AttributeError:              # a move class with __slots__: configure per call
            pass
    return body[1]


def propose_native(body, ctx):
    """Run a configured native body (``native_body``) on ``ctx.state``: ``(journal or None,
    trace, work, deterministic)`` or None, the fields of ``propose_on``'s Proposal.  The body's
    RNG is seeded with ``ctx.seed`` (the step's replay seed) or, without one, copied from and
    back to ``ctx.rng``."""
    seed = ctx.seed
    return ctx.state.propose(body.handle, seed if seed is not None else ctx.rng, ctx.budget,
                             ctx.phase, ctx.best_key)


def propose_on(move, ctx):
    """``move.propose(ctx)`` for any chain state: the Python move on a Python state, the
    native body on a native state when there is one, else the bridge."""
    state = ctx.state
    if not is_native(state):
        return move.propose(ctx)
    body = native_body(move, state, ctx)
    if body is None:
        return bridge_propose(move, ctx)
    seed = getattr(ctx, 'seed', None)
    out = state.propose(body.handle, seed if seed is not None else ctx.rng, ctx.budget,
                        ctx.phase, list(ctx.best_key) if ctx.best_key is not None else None)
    if out is None:
        return None
    journal, trace, work, deterministic = out
    return Proposal(move.name, journal, trace, work, deterministic)


def move_state(move):
    """``move.state()``, or the native body's memory when the move ran natively."""
    body = getattr(move, '_xf_native_body', None)
    if body is not None:
        return body[1].handle.memory()
    return move.state()


def load_move_state(move, data):
    move.load_state(data)
    body = getattr(move, '_xf_native_body', None)
    if body is not None:
        body[1].handle.load_memory(data)


def native_repair_to(state, settings, objective, target):
    """``f(state, goal, rng, budget, tries) -> bool`` running ``DepthRepair.repair_to`` natively
    on native states of ``state``'s module (the ``depth.repair.repair_to`` body, configured
    once), or None when there is no such body or ``depth.repair`` is not allowed natively."""
    module = sys.modules.get(type(state).__module__)
    name = 'depth.repair.repair_to'
    if (not is_native(state) or module is None or not module.has_move(name)
            or not _native_moves_allowed('depth.repair')):
        return None
    handle = module.configure(name, move_params(settings, objective, target))

    def run(st, goal, rng, budget, tries):
        out = st.propose(handle, rng, budget, 'repair', [int(goal), int(tries)])
        return bool(out[1]['ok'])
    return run


# The bridge keeps one Python mirror per native chain state (the last few states), synced to
# the native state's value set before every bridged proposal: building a Python ValueSet with
# its pair-sum index costs O(|U|^2) (0.2 s at |U| 670), syncing costs a few set operations.
_MIRRORS_MAX = 4
_mirrors = {}   # id(native) -> [native, mirror, open python journal or None, digest before, after]


def _sync_mirror(native):
    """The Python mirror of ``native``, holding exactly its values, cap, level-1 restriction
    and pair-sum setting."""
    ent = _mirrors.get(id(native))
    if ent is None or ent[0] is not native:
        while len(_mirrors) >= _MIRRORS_MAX:
            _mirrors.pop(next(iter(_mirrors)))
        mirror = python_state(native, pairsums=native.pairsums)
        _mirrors[id(native)] = [native, mirror, None, None, native.digest()]
        return mirror
    _, mirror, j, before, after = ent
    digest = native.digest()
    if j is not None:
        ent[2] = None
        if j.open:
            # the last bridged move's edits: kept if the engine kept them, else undone
            if digest == after:
                mirror.commit(j)
            else:
                mirror.rollback(j)
                after = before
    if digest != after:
        # U changed outside the bridge (another kernel user): sync by set difference
        nk = native.key()
        mk = mirror.key()
        allow = mirror.l1allow
        mirror.l1allow = None                     # re-insertions are not restricted
        try:
            gone = sorted(mk - nk)
            if gone:
                mirror.remove(gone)
            for w in sorted(nk - mk):
                mirror.add(w)
        finally:
            mirror.l1allow = allow
    ent[4] = digest
    if mirror.l1allow != native.l1allow:
        mirror.l1allow = native.l1allow           # (both frozensets; no re-validation)
    if (mirror.p2 is not None) != native.pairsums:
        if native.pairsums:
            mirror.enable_pairsums()
        else:
            mirror.disable_pairsums()
    return mirror


def bridge_propose(move, ctx):
    """The Python ``move`` on the Python mirror of the native state; its net edits applied to
    the native state inside a native journal.

    The mirror holds the native state's values (same cap, pair-sum setting and level-1
    restriction; a Python state is a pure function of these, see core/valueset.py), so the
    move sees the same state, RNG, budget and context as on the Python backend.  Returns the
    move's Proposal with the native journal (None when the move did not touch the state).
    """
    native = ctx.state
    mirror = _sync_mirror(native)
    sub = MoveContext(state=mirror, target=ctx.target, objective=ctx.objective,
                      best_key=ctx.best_key, rng=ctx.rng, cfg=ctx.cfg, budget=ctx.budget,
                      archive=ctx.archive, phase=ctx.phase, settings=ctx.settings)
    seed = getattr(ctx, 'seed', None)
    if seed is not None:
        sub.seed = seed
    prop = move.propose(sub)
    if prop is None or prop.journal is None:
        return prop
    ent = _mirrors[id(native)]
    ent[2] = prop.journal
    ent[3] = native.digest()
    added, removed = prop.journal.changes()
    j = native.journal()
    try:
        native.apply_changes(added, removed)
    except BaseException:
        native.rollback(j)
        ent[2] = None
        mirror.rollback(prop.journal)
        raise
    ent[4] = native.digest()
    prop.journal = j
    return prop
