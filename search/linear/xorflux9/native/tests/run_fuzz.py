"""Build and run the native kernel fuzzer under AddressSanitizer + UndefinedBehaviorSanitizer.

    python3 search/linear/xorflux9/native/tests/run_fuzz.py [--seconds S] [--seed N]
                                                            [--width W ...] [--no-sanitize]

Builds ``fuzz_kernel.cpp`` + ``kernel.cpp`` once per mask width into a temporary directory
(never into the package), then runs the three binaries in parallel for ``--seconds`` each
(default 60).  Any sanitizer report, invariant failure or crash fails the run (exit 1) and
prints the binary's output, which names the seed and operation to reproduce it:
``fuzz_kernel <seconds> <seed>``.
"""
import argparse
import os
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
NATIVE = os.path.dirname(HERE)
CXX = os.environ.get('CXX', 'g++')
SAN = ['-fsanitize=address,undefined', '-fno-sanitize-recover=all', '-fno-omit-frame-pointer']


def build(width, out_dir, sanitize=True):
    exe = os.path.join(out_dir, 'fuzz_kernel_w%d' % width)
    cmd = [CXX, '-std=c++17', '-O1', '-g', '-ffp-contract=off', '-Wall', '-Wextra',
           '-DXF_WORDS=%d' % width, '-I' + NATIVE, *(SAN if sanitize else []),
           os.path.join(HERE, 'fuzz_kernel.cpp'), os.path.join(NATIVE, 'kernel.cpp'), '-o', exe]
    proc = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if proc.returncode != 0:
        raise SystemExit('build failed (width %d):\n%s' % (width, proc.stdout))
    return exe


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split('\n')[0])
    ap.add_argument('--seconds', type=float, default=60.0)
    ap.add_argument('--seed', type=int, default=None)
    ap.add_argument('--width', type=int, action='append', choices=(1, 2, 4))
    ap.add_argument('--no-sanitize', action='store_true')
    args = ap.parse_args(argv)
    widths = args.width or [1, 2, 4]
    seed = args.seed if args.seed is not None else int(time.time())
    env = dict(os.environ, ASAN_OPTIONS='detect_leaks=1:abort_on_error=0:halt_on_error=1',
               UBSAN_OPTIONS='print_stacktrace=1:halt_on_error=1')
    with tempfile.TemporaryDirectory(prefix='xorflux9-fuzz-') as tmp:
        from concurrent.futures import ThreadPoolExecutor
        with ThreadPoolExecutor(len(widths)) as pool:
            built = pool.map(lambda w: build(w, tmp, not args.no_sanitize), widths)
        exes = dict(zip(widths, built))
        procs = {w: subprocess.Popen([exes[w], str(args.seconds), str(seed + w)], env=env,
                                     stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
                 for w in widths}
        failed = False
        for w, p in procs.items():
            out, _ = p.communicate()
            bad = p.returncode != 0 or 'runtime error' in out or 'ERROR: AddressSanitizer' in out
            failed |= bad
            print(('FAIL ' if bad else '') + out.strip())
    return 1 if failed else 0


if __name__ == '__main__':
    sys.exit(main())
