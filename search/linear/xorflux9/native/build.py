"""Build the native kernel modules ``_xfnative_w1/_w2/_w4`` (64/128/256-bit masks).

    python3 search/linear/xorflux9/native/build.py [--force] [--sanitize] [--width W ...] [-q]

Each module is one g++ invocation over every ``native/*.cpp`` (so a new move file needs no
build change), with CPython's include path from ``sysconfig``:

    g++ -O3 -std=c++17 -ffp-contract=off -fPIC -shared -fvisibility=hidden -DXF_WORDS=<w>
        -DXF_SOURCE_HASH=<hash> -I<python include> native/*.cpp -o native/_xfnative_w<w><EXT_SUFFIX>

Never ``-ffast-math``: extract() compares doubles and must round exactly like Python.
The source hash (sha256 of the native sources and the flags) is compiled into the module;
the build is incremental by that hash (a module whose embedded hash matches is left alone)
and the loader (``core/native_state.py``) refuses a module whose hash does not match the
sources next to it, so a module built from other sources is not loaded.  The three widths are built in parallel
(at most 3 compiler processes); output goes to a temporary file first and is renamed into
place, so a concurrent reader never sees a half-written module.

``--sanitize`` builds AddressSanitizer + UndefinedBehaviorSanitizer modules into a temporary
directory (never into ``native/``) and prints how to load them (they need ``LD_PRELOAD`` of
libasan).  The C++ fuzz harness is ``native/tests/run_fuzz.py``.

From Python: ``ensure_built()`` builds what is missing or stale and returns a report.
A frozen campaign copy is never rebuilt (``ensure_built`` is a no-op where the modules are
up to date, and the freezer copies the modules built here).
"""
import argparse
import hashlib
import os
import shutil
import subprocess
import sys
import sysconfig
import tempfile
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
WIDTHS = (1, 2, 4)
CXX = os.environ.get('CXX', 'g++')
# -O3: a few percent faster than -O2 on the LNS/depth-heavy maps, same results bit for bit
# (bench9/perf_steps.py digests).  No -march: a frozen run carries its .so to other x86-64
# hosts, and x86-64-v2/v3 measured no gain.  No LTO: no measurable gain, and it drops the
# unreferenced source-hash marker the loader checks.  Never -ffast-math; -ffp-contract=off
# keeps float results identical to the Python reference.
OPT = ['-O3']
FLAGS = ['-std=c++17', '-ffp-contract=off', '-fno-strict-aliasing', '-fPIC', '-shared',
         '-fvisibility=hidden', '-Wall', '-Wextra', '-Wno-missing-field-initializers',
         '-Wno-cast-function-type']
SAN_FLAGS = ['-O1', '-g', '-fno-omit-frame-pointer', '-fsanitize=address,undefined',
             '-fno-sanitize-recover=undefined']
MARKER = b'XF_SOURCE_HASH='


def ext_suffix():
    return sysconfig.get_config_var('EXT_SUFFIX') or '.so'


def module_name(width):
    return '_xfnative_w%d' % width


def module_path(width, directory=HERE):
    return os.path.join(directory, module_name(width) + ext_suffix())


def sources(directory=HERE):
    """The translation units and headers that make up a module (sorted file names)."""
    names = sorted(f for f in os.listdir(directory)
                   if f.endswith(('.cpp', '.hpp')) and os.path.isfile(os.path.join(directory, f)))
    return names


def source_hash(directory=HERE, extra=()):
    """sha256 (first 16 hex digits) of the native sources and the compile flags."""
    h = hashlib.sha256()
    for name in sources(directory):
        with open(os.path.join(directory, name), 'rb') as f:
            data = f.read()
        h.update(name.encode() + b'\0' + str(len(data)).encode() + b'\0' + data)
    # Flags and the Python ABI (major.minor) only: not the compiler's path (CXX) or Python's
    # patch version, which change between shells and upgrades without changing behaviour and
    # made frozen runs (which never rebuild) fall back to the Python kernel silently.
    h.update(' '.join(OPT + FLAGS + list(extra)).encode())
    h.update(('%d.%d' % sys.version_info[:2]).encode())
    return h.hexdigest()[:16]


def embedded_hash(path):
    """The XF_SOURCE_HASH compiled into a module file, or None."""
    try:
        with open(path, 'rb') as f:
            data = f.read()
    except OSError:
        return None
    i = data.find(MARKER)
    if i < 0:
        return None
    j = data.find(b';', i)
    if j < 0:
        return None
    return data[i + len(MARKER):j].decode('ascii', 'replace')


def is_current(width, directory=HERE):
    return embedded_hash(module_path(width, directory)) == source_hash(directory)


def compile_command(width, out, digest, sanitize=False, directory=HERE):
    include = sysconfig.get_paths()['include']
    cpp = [os.path.join(directory, f) for f in sources(directory) if f.endswith('.cpp')]
    flags = (SAN_FLAGS if sanitize else OPT) + FLAGS
    return ([CXX] + flags + ['-DXF_WORDS=%d' % width, '-DXF_SOURCE_HASH="%s"' % digest,
                             '-I' + include, '-I' + directory] + cpp + ['-o', out])


def _build_one(width, dest_dir, digest, sanitize, results, directory):
    final = module_path(width, dest_dir)
    fd, tmp = tempfile.mkstemp(prefix='.%s.' % module_name(width), suffix='.so.tmp', dir=dest_dir)
    os.close(fd)
    cmd = compile_command(width, tmp, digest, sanitize, directory)
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        if proc.returncode != 0:
            results[width] = ('failed', proc.stdout)
            return
        os.chmod(tmp, 0o755)
        os.replace(tmp, final)
        results[width] = ('built', proc.stdout)
    except OSError as e:
        results[width] = ('failed', str(e))
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def _lock(directory):
    """Serialise concurrent builds of the same source tree (an fcntl lock in the temp dir)."""
    try:
        import fcntl
    except ImportError:          # pragma: no cover - not POSIX
        return None
    key = hashlib.sha256(os.path.realpath(directory).encode()).hexdigest()[:16]
    path = os.path.join(tempfile.gettempdir(), 'xorflux9-native-%s.lock' % key)
    f = open(path, 'w')
    fcntl.flock(f, fcntl.LOCK_EX)
    return f


def build(widths=WIDTHS, force=False, sanitize=False, quiet=False, directory=HERE, dest=None):
    """Build the modules; returns {width: 'up to date' | 'built' | 'failed: <log>'}.

    ``dest`` defaults to ``directory`` (or a temp dir for sanitized builds).
    """
    if shutil.which(CXX) is None:
        return {w: 'failed: no %s on PATH' % CXX for w in widths}
    if sysconfig.get_paths().get('include') is None or not os.path.exists(
            os.path.join(sysconfig.get_paths()['include'], 'Python.h')):
        return {w: 'failed: Python.h not found' for w in widths}
    if sanitize:
        dest = dest or os.path.join(tempfile.gettempdir(), 'xorflux9-native-asan')
    dest = dest or directory
    os.makedirs(dest, exist_ok=True)
    lock = _lock(dest)
    try:
        digest = source_hash(directory, SAN_FLAGS if sanitize else ())
        todo = [w for w in widths
                if force or embedded_hash(module_path(w, dest)) != digest]
        report = {w: 'up to date' for w in widths if w not in todo}
        results = {}
        threads = [threading.Thread(target=_build_one,
                                    args=(w, dest, digest, sanitize, results, directory))
                   for w in todo]
        for t in threads:
            t.start()
        for t in threads:
            t.join()
        for w in todo:
            status, log = results.get(w, ('failed', 'no result'))
            report[w] = status if status == 'built' else 'failed: ' + log
            if not quiet:
                print('xorflux9 native: %s %s%s' % (
                    module_path(w, dest), status,
                    ('\n' + log) if log.strip() else ''), file=sys.stderr)
        return dict(sorted(report.items()))
    finally:
        if lock is not None:
            lock.close()


def ensure_built(widths=WIDTHS, quiet=True):
    """Build missing or stale modules in place; returns the build report.

    Cheap when everything is current (hashes the sources, reads the three module files).
    Never raises for a compiler failure: the report says 'failed: ...' and the loader then
    falls back to the Python kernel (backend auto) or raises (backend native).
    """
    try:
        if all(is_current(w) for w in widths):
            return {w: 'up to date' for w in widths}
        return build(widths, quiet=quiet)
    except OSError as e:
        return {w: 'failed: %s' % e for w in widths}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--force', action='store_true', help='rebuild even when up to date')
    ap.add_argument('--sanitize', action='store_true',
                    help='ASan+UBSan modules into a temp dir (not native/)')
    ap.add_argument('--width', type=int, action='append', choices=WIDTHS,
                    help='only this width (repeatable)')
    ap.add_argument('--dest', help='output directory (default: native/, or a temp dir with --sanitize)')
    ap.add_argument('-q', '--quiet', action='store_true')
    args = ap.parse_args(argv)
    widths = tuple(args.width) if args.width else WIDTHS
    report = build(widths, force=args.force, sanitize=args.sanitize, quiet=args.quiet,
                   dest=args.dest)
    dest = args.dest or (os.path.join(tempfile.gettempdir(), 'xorflux9-native-asan')
                         if args.sanitize else HERE)
    for w, status in report.items():
        print('%s: %s' % (module_path(w, dest), status.split('\n')[0]))
    if args.sanitize and all(s != 'failed' and not s.startswith('failed') for s in report.values()):
        lib = subprocess.run([CXX, '-print-file-name=libasan.so'], stdout=subprocess.PIPE,
                             text=True).stdout.strip()
        print('load with: ASAN_OPTIONS=detect_leaks=0 LD_PRELOAD=%s PYTHONPATH=%s python3 ...'
              % (lib, dest))
    return 0 if all(not s.startswith('failed') for s in report.values()) else 1


if __name__ == '__main__':
    sys.exit(main())
