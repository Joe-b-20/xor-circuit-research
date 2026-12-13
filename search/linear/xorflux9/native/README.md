# native/ - the C++ value-set kernel

An exact C++17 port of `core/valueset.py` (`ValueSet`), exposed to Python as
`_xfnative_w1` / `_xfnative_w2` / `_xfnative_w4` (64 / 128 / 256-bit masks), plus the native
bodies of `walk.remove1`, `walk.expand`, `lns.rebuild` and `depth.repair`, the split scan of
`depth3.anneal` and the scaffold they are written in.  Tested on CPython 3.12 only: the C++
reproduces that version's `random.Random` stream and relies on its hashes.  Contract E1 (V9-ARCHITECTURE.md): for every operation sequence the
native state's observables equal the Python state's (levels, canonical witnesses, children,
triples, U, ok/depth/count/size, live/gates, `Undo.removed`/`stuck`, `Journal.changes`, the
repair enumerations, `unlocks`, `strands`, `extract`, `peel`), including the random numbers
`extract` and `peel` draw.  Contract E3: the engine produces the same StepResult stream on
either kernel (`tests/test_native_engine.py`).

## Files

| file | what |
|---|---|
| `mask.hpp` | `xf::Mask`: `XF_WORDS` x 64-bit words, numeric order (`<` compares like Python ints) |
| `tables.hpp` | open-addressing `MaskTable` (mask -> two ints), `TempMaskSet`, epoch-stamped `Marks` |
| `budget.hpp` | `xf::Budget`, exact twin of `core/budget.py` (`tick`, `exhausted`, `child`, clock checks every `check_every`) |
| `pyrandom.hpp` | `xf::PyRandom`, bit-exact CPython `random.Random` (seed, random, getrandbits, randbelow, shuffle, choice, sample, getstate/setstate) |
| `trace.hpp` | `xf::Value`: JSON-like value (None/bool/int/mask/float/str/list/insertion-ordered dict) for traces and move memory |
| `kernel.hpp` / `kernel.cpp` | `xf::ValueSet`, the kernel (API below) |
| `moves.hpp` | move scaffold: `NativeMove`, `MoveResult`, `Params`, `MoveContextN`, the registry table type |
| `moves_registry.cpp` | the table of native move bodies (one line per move) |
| `moves_common.hpp` | helpers shared by the move bodies |
| `moves_walk.cpp` | `walk.remove1`, `walk.expand` |
| `moves_lns.cpp`, `rebuild.hpp` / `rebuild.cpp` | `lns.rebuild` and the rebuild strategies |
| `moves_depth.cpp` | `depth.repair` |
| `depth3_scan.cpp` | the split scan of `moves/depth3.py` (`depth3_compile`, `depth3_scan`); the annealer itself is Python |
| `moves_example.cpp` | `native.example_drop`, a trivial move that exercises the scaffold (tested against its Python twin) |
| `module.cpp` | CPython binding (no pybind11): `ValueSet`, `Journal`, `Undo`, `MoveHandle`, `configure`, `move_names`, `has_move` |
| `build.py` | builds the three modules; `ensure_built()` |
| `tests/fuzz_kernel.cpp`, `tests/run_fuzz.py` | self-checking C++ fuzzer, run under ASan + UBSan |
| `tests/test_pyrandom.*` | PyRandom against CPython |

Python side: `core/native_state.py` (loader, backend choice, bridge, `propose_on`),
`tests/test_native_kernel.py` (differential tests), `tests/test_native_engine.py` (E3).

## Building

    python3 search/linear/xorflux9/native/build.py            # incremental, prints what it built
    python3 search/linear/xorflux9/native/build.py --force    # rebuild all three
    python3 search/linear/xorflux9/native/build.py --sanitize # ASan+UBSan modules into $TMPDIR

One g++ call per width over every `native/*.cpp` (so new move files need no build change):
`-O3 -std=c++17 -ffp-contract=off -fno-strict-aliasing -fPIC -shared -fvisibility=hidden` with CPython's include
path from `sysconfig`; never `-ffast-math` (extract compares doubles exactly as Python does).
A sha256 of the sources and flags is compiled into each module (`XF_SOURCE_HASH`); the build
is incremental by that hash, and the loader refuses a module whose hash does not match the
sources next to it ("stale build") instead of running it.  `build.py` exits with status 1
when a module fails to build.  The loader
(`core.native_state.load`) builds missing or stale modules on first use unless
`XORFLUX9_NATIVE_BUILD=0`, and never inside a frozen campaign copy
(`<run>/source/xorflux9`), which carries the modules built at freeze time
(`campaign/freeze.py` calls `ensure_built()` first; the `.so` files are hashed in the source
manifest like every other file).  Without g++ or `Python.h` the engine falls back to the
Python kernel (`engine.backend = auto`) or raises (`engine.backend = native`).

## Choosing the kernel

`engine.backend` (`auto` | `native` | `python`, default `auto`): `auto` uses the native kernel
when the module loads, the target has no `timing` entry (`core/timed.py` has no native port)
and n <= 256.  The environment variable `XORFLUX9_BACKEND=python|native|auto` overrides
`auto` (run a whole test suite on the Python kernel with `XORFLUX9_BACKEND=python`).  The
engine emits one `backend` event (`backend`, `reason`) at start, and native checkpoints carry
`"backend": "native"` (informational: a checkpoint resumes on either kernel).

## Moves on a native state

`core.native_state.propose_on(move, ctx)` is what the engine (and `engine/replay.py`) calls:

* the move has a native body (`moves_registry.cpp` has its name and `XORFLUX9_NATIVE_MOVES`
  allows it: `all` (default), `none`, or a comma list) -> the body runs on the native state;
* otherwise the **bridge**: the Python move runs on a Python mirror `ValueSet` (same values,
  cap, pair-sum setting and level-1 restriction, kept in sync with the native state by an
  O(1) digest test and set differences), and its net edits (`journal.changes()`) are applied
  to the native state inside a native journal (`apply_changes`: remove, then add).  The
  Proposal goes back with the native journal.  Every registered move therefore runs
  unchanged on the native backend; E3 checks the result is identical to the Python backend.

## Adding a native move (exact steps)

1. Write `native/moves_<family>.cpp`:

   ```cpp
   #include "moves.hpp"
   namespace xf {
   namespace {
   struct MyCfg { int64_t top_k; double noise; };          // parse knobs ONCE
   class MyMove : public NativeMove {
   public:
       explicit MyMove(const Params& p)
           : cfg_{p.get_int("moves.walk.repair.top_k"), p.get_double("moves.walk.repair.noise")} {}
       MoveResult propose(ValueSet& st, PyRandom& rng, Budget& budget,
                          const MoveContextN& ctx) override {
           MoveResult r;
           const int64_t work0 = budget.used;
           r.trace["components"] = Value::list({Value::str("...")});
           JournalRef j = st.journal();
           // ... edit st exactly as the Python move does, drawing from rng in the same order
           // and ticking budget the same amount ...
           r.has_journal = true;          // or st.rollback(j) and leave has_journal false
           r.journal = j;                 //   (Proposal(journal=None)); r.none = true for None
           r.work = budget.used - work0;
           return r;
       }
       Value memory() const override { return Value::dict(); }      // == Python move.state()
       void load_memory(const Value& d) override { (void)d; }        // == load_state(d)
   private:
       MyCfg cfg_;
   };
   }  // namespace
   std::unique_ptr<NativeMove> make_my_move(const Params& p) {
       return std::unique_ptr<NativeMove>(new MyMove(p));
   }
   }  // namespace xf
   ```

   A stateless move can instead be a function
   `MoveResult my_fn(ValueSet&, PyRandom&, Budget&, const Params&, const MoveContextN&)`
   registered through `make_function_move<&my_fn>`.

2. Register it: add the declaration and one line to `kMoveTable` in `moves_registry.cpp`:

   ```cpp
   std::unique_ptr<NativeMove> make_my_move(const Params& p);
   ...
       {"walk.repair", &make_my_move},     // the Python move's registry name
   ```

3. Build (`build.py`, or just run the tests: the loader rebuilds stale modules) and add a
   test that runs the Python move and the native body from the same state, seed, budget and
   memory and compares the trace, work, journal changes, state and memory (see
   `ExampleMoveTest` in `tests/test_native_kernel.py`), plus an E3 case in
   `tests/test_native_engine.py` that schedules the move.

Rules for bodies (contract E2): the trace must equal the Python trace (same keys, values and
key order; masks as `Value::mask`), `work` the same, the same RNG draws in the same order
(sort before drawing: kernel iteration orders are unspecified), and the same final state.
`deterministic = false` only when a wall-clock deadline shaped the result.  If the body
throws, the binding rolls back every journal it left open and raises RuntimeError.

What a body receives: `Params` (built once per move instance by `configure`):
`settings` = `Settings.values` (every knob, flattened `"section.knob"` keys; JSON scalars and
lists only), `objective` = `{kind, depth_cap, gate_limit, soft_depth_slack, search_cap}`,
`target` = `{name, n_inputs, rows}`.  `MoveContextN`: `phase`, `best_key` (list).  RNG: on
the engine path with `engine.replay_seeds` (default) the body's `PyRandom` is seeded with the
step's 63-bit seed (`seed_u64`, identical to the Python proposal RNG after `_seed_rng`); with
`replay_seeds = false` the engine RNG's full state is copied in and written back.  Budget: the
proposal `Budget` (limit, used, deadline, check_every, stop flag) is copied in and `used` /
expiry written back.

Python-side call (what `propose_on` does):

    handle = module.configure(name, params_dict)          # once per move instance
    out = state.propose(handle, seed_or_random, budget, phase, best_key)
    # None, or (journal or None, trace dict, work, deterministic)
    handle.memory(); handle.load_memory(d)                # checkpoint / resume

## Kernel C++ API (kernel.hpp)

Slots: every value of U (inputs too) lives in a `Slot` (int32); inputs are slots 0..n-1.
Keep masks, not slots, across mutations.  All accessors are O(1):
`mask(s)`, `level(s)` (-1 = stuck), `par(s)` (slot of the smaller witness operand, -1 for
inputs/stuck), `par_other(s)`, `kids(s)` (vector, unordered), `for_each_recipe(s, f(x, y))`
(Python `tri[v]` as pairs, unordered), `degree(s)`, `is_input`, `is_target`, `realized`,
`slot_of(mask)` / `contains(mask)` (hash probe), `level_of(mask)`.
Iteration: `alive_slots()` (unordered), `sorted_values()` (non-input slots ascending by mask,
cached; equals Python `values()`), `targets()`, `rows()`, `is_target_mask(m)`.
Queries: `ok()` O(1), `depth()` (-1 = None), `count()` O(1), `size()`, `live(out)`,
`gates(gates, outputs)`, `digest()` (order-free 64-bit digest of U).
Mutations: `add(w)`, `add(w, partners, k)`, `add_unrestricted(w)`, `remove(masks, k)` /
`remove_slots(slots, k)` -> `UndoRef`, `restore(u)`, `release(u)`, `retain(TempMaskSet)`,
`trim()`, `journal()` -> `JournalRef`, `commit(j)`, `rollback(j)`, `journal_open(j)`,
`journal_depth()`, `journal_changes(j, added, removed)`, `apply_changes(added, removed)`.
Undo records: `undo_removed_count/undo_removed(u, i)` (removal order),
`undo_stuck_count/undo_stuck(u, i)` (slots), `undo_stuck_has_target(u)`.
Repair: `repair_candidates(stuck, forbid, nforbid, out)`, `valid_repairs(stuck, forbid,
nforbid, out, PartnerMap*)`, `unlocks(w, stuck)`, `strands(slot, mode, among)` (mode 0 =
None, 1 = targets, 2 = `among` slots).  Rebuild: `extract(cost_fn, rng, noise, out)`,
`peel(rng, Budget*)`.  Index: `enable_pairsums()`, `disable_pairsums()`, `p2_sync()`.
Level 1: `restrict_level1(&allowed)` (returns the offending masks; empty = applied),
`restrict_level1(nullptr)` lifts it.  `check()` returns "" or the first broken invariant.
Complexities are listed at the top of `kernel.hpp`.  With no journal open, `add`, `trim`
and `peel` keep nothing; `remove`/`retain` keep their record until `restore` or `release`.

Internals worth knowing: one undo log with arenas (no per-operation heap allocation in steady
state); triple table with O(1) unlink; lazy pair-sum index ported from Python (base
`U - p2_added + p2_removed`, synced when the outermost journal opens or > 64 changes are
pending).  A value removed while the index counts it keeps its slot as a *zombie* until the
next sync; a value whose slot is still named by a removal record in the log is *parked*
(its slot is never reused until the record is gone), so restore and rollback always put a
value back into its own slot.

## Python binding notes

Masks are Python ints; `values()` sorted list; `key()` frozenset; `live()` set; `gates()`
`(list of (a, b) tuples, list)`; `remove()`/`retain()` return an `Undo` with `.removed`
(tuple) and `.stuck` (set); `journal()` returns a `Journal` (`.open`, `.state`, `.mark`,
`.changes()`).  Read-only attributes `n`, `inputs`, `iset`, `rows`, `targets`, `tset`, `cap`,
`l1allow`, `pairsums`.  Snapshots for tests and cold code: `level_dict()`, `par_dict()`,
`kids_dict()`, `tri_dict()` (also as the properties `level`, `par`, `kids`, `tri`: O(|U|)
copies, never use them in hot code).  `extract`/`peel` take a `random.Random` (its C state is
read and written directly when the layout probe at import succeeds, `FAST_RNG`; else through
getstate/setstate) and `peel` a `core.budget.Budget` (mirrored back).

Known differences from the Python kernel (none observable by the engine):

* `retain(keep).removed` is in ascending order; Python's follows the insertion history of its
  `tri` dict (the set is the same).
* Restoring an `Undo` whose journal was already closed raises ValueError (Python silently
  re-applies it); restoring a removal made with no journal open works as in Python.
* `unlocks(w, stuck)` outside its precondition (`stuck` = the unlevelled members of U): a
  `stuck` value that is not in U always raises KeyError (Python raises KeyError when its
  search reaches that value, which depends on set iteration order, else it answers).  No
  caller in the package passes such values (`valid_repairs` filters them first).
* Masks wider than the module (n > 64 / 128 / 256 bits) are rejected with ValueError.

## Tests

    cd search/linear
    python3 -m unittest xorflux9.tests.test_native_kernel   # differential, all widths
    python3 -m unittest xorflux9.tests.test_native_engine   # E3: python vs native engine
    XF9_FUZZ=50 python3 -m unittest xorflux9.tests.test_native_kernel   # long fuzz
    python3 xorflux9/native/tests/run_fuzz.py --seconds 900               # C++ fuzz, ASan+UBSan (not run in CI)
    XORFLUX9_BACKEND=python python3 -m unittest discover -s xorflux9/tests -t .
