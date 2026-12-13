#!/usr/bin/env python3
"""Negative tests: python3 negative_tests.py [CIRCUIT.circ.txt ...]

For each circuit (default: joltik-xor42-depth9, aes-sbox-bottom-xor28-depth5 and
bkl16-8x8-gf256-xor508-depth4) a correct certificate is generated and must check, then mutated
certificates are generated and must FAIL to check:

  operand      one operand of one gate replaced by another earlier signal
  drop-gate    one gate removed (later gates and outputs keep their indices)
  output       one output index replaced by another signal
  forward-ref  one gate reads a signal defined after it
  depth-1      the claim D replaced by D-1
  gates-1      the claim G replaced by G-1
  depth+1      the claim D replaced by D+1 (the claim is exact)
  matrix-bit   one matrix entry flipped
  xnor         one gate turned into an XNOR
  src-matrix   the certificate's literals are correct but one byte of the embedded matrix file
               is changed (a 0 to a 1): <name>_source must fail
  src-circuit  one operand name in the embedded circuit file is changed: <name>_source must fail

Literal mutations are rendered without the source files, so the only theorem that can fail is
<name>_correct; source mutations keep the correct literals, so only <name>_source can fail.
Writes results/negative.md and results/negative.json.  Standard library only.
"""
import json
import random
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gen_cert  # noqa: E402
from certify import LAKE, PKG, REPO  # noqa: E402

DEFAULT = ["circuits/joltik/joltik-xor42-depth9.circ.txt",
           "circuits/aes-sbox-bottom/aes-sbox-bottom-xor28-depth5.circ.txt",
           "circuits/bkl16-8x8-gf256/bkl16-8x8-gf256-xor508-depth4.circ.txt"]


def lean(path):
    p = subprocess.run([LAKE, "env", "lean", str(path)], cwd=PKG, capture_output=True, text=True,
                       timeout=1800)
    out = p.stdout + p.stderr
    errs = [l for l in out.splitlines() if "error" in l]
    return p.returncode, errs, out


def failing_theorems(text, out):
    """Names of the theorems whose line carries an error."""
    lines = text.splitlines()
    names = set()
    for m in re.finditer(r":(\d+):\d+: error", out):
        ln = int(m[1])
        for i in range(ln - 1, -1, -1):
            mm = re.match(r"theorem (\w+)", lines[i]) if i < len(lines) else None
            if mm:
                names.add(mm[1])
                break
    return sorted(names)


def mutations(d, rng):
    n, gates, outs = d["n"], d["gates"], d["outputs"]
    k = rng.randrange(len(gates) // 2, len(gates))
    a, b = gates[k]
    other = next(s for s in range(n + k) if s not in (a, b))
    yield "operand", dict(gates=gates[:k] + [(a, other)] + gates[k + 1:]), "gate %d: (%d,%d) -> (%d,%d)" % (k, a, b, a, other)
    j = rng.randrange(len(gates))
    yield "drop-gate", dict(gates=gates[:j] + gates[j + 1:], G=d["G"] - 1), "gate %d removed (claim G-1)" % j
    r = rng.randrange(len(outs))
    alt = next(s for s in range(n + len(gates) - 1, -1, -1) if s != outs[r])
    yield "output", dict(outputs=outs[:r] + [alt] + outs[r + 1:]), "output %d: %d -> %d" % (r, outs[r], alt)
    k2 = rng.randrange(0, len(gates) - 1)
    yield "forward-ref", dict(gates=gates[:k2] + [(gates[k2][0], n + k2 + 1)] + gates[k2 + 1:]), "gate %d reads signal %d" % (k2, n + k2 + 1)
    yield "depth-1", dict(D=d["D"] - 1), "claim depth %d" % (d["D"] - 1)
    yield "gates-1", dict(G=d["G"] - 1), "claim %d gates" % (d["G"] - 1)
    yield "depth+1", dict(D=d["D"] + 1), "claim depth %d" % (d["D"] + 1)
    rr, cc = rng.randrange(len(d["rows"])), rng.randrange(d["mn"])
    yield "matrix-bit", dict(rows=d["rows"][:rr] + [d["rows"][rr] ^ (1 << cc)] + d["rows"][rr + 1:]), "row %d bit %d flipped" % (rr, cc)
    kx = next(i for i in range(len(gates) - 1, -1, -1) if i not in d["xnor"])
    yield "xnor", dict(xnor=sorted(d["xnor"] + [kx])), "gate %d made XNOR" % kx


def render(d, sources=None):
    return gen_cert.render(d["name"], d["n"], d["gates"], d["outputs"], d["xnor"], d["mn"],
                           d["rows"], d["consts"], d["G"], d["D"], sources=sources, notes=["(negative test)"])


def main(argv):
    rng = random.Random(20261212)
    files = [REPO / f for f in (argv or DEFAULT)]
    outdir = PKG / "certs" / "negative"
    outdir.mkdir(parents=True, exist_ok=True)
    results = []
    for f in files:
        mat = sorted(f.parent.glob("*.mat.txt"))[0]
        base = gen_cert.from_circ(f, mat)
        stem = gen_cert.ident(base["name"])
        cases = [("original", {}, "unchanged", base["sources"])]
        cases += [(nm, ch, desc, None) for nm, ch, desc in mutations(base, rng)]
        cb, mb = base["sources"]
        mtext = mb.decode()
        # flip the first matrix entry after the header lines
        hdr = len("\n".join(mtext.split("\n")[:2])) + 1
        pos = next(i for i in range(hdr, len(mtext)) if mtext[i] in "01")
        mb2 = (mtext[:pos] + ("1" if mtext[pos] == "0" else "0") + mtext[pos + 1:]).encode()
        cases.append(("src-matrix", {}, "matrix file byte %d flipped" % pos, (cb, mb2)))
        ctext = cb.decode()
        m = list(re.finditer(r"^(XN?OR \S+ )(\S+)( \S+)", ctext, re.M))[len(base["gates"]) // 2]
        repl = "x0" if m[2] != "x0" else "x1"
        cb2 = (ctext[:m.start(2)] + repl + ctext[m.end(2):]).encode()
        cases.append(("src-circuit", {}, "circuit file: %s -> %s in '%s'" % (m[2], repl, m[0].strip()), (cb2, mb)))
        for nm, change, desc, sources in cases:
            d = dict(base, **change)
            text = render(d, sources)
            path = outdir / ("%s__%s.lean" % (stem, nm.replace("-", "_").replace("+", "p")))
            path.write_text(text)
            rc, errs, out = lean(path)
            failed = failing_theorems(text, out)
            expect_ok = nm == "original"
            good = (rc == 0) if expect_ok else (rc != 0)
            results.append(dict(circuit=f.name, mutation=nm, change=desc, lean_rc=rc,
                                failing_theorems=failed, as_expected=good,
                                first_error=(errs[0][:200] if errs else "")))
            print("%-4s %-45s %-12s %-50s fails: %s" % ("ok" if good else "BAD", f.name, nm, desc,
                                                        ",".join(failed) or "-"), flush=True)
    res = HERE / "results"
    res.mkdir(exist_ok=True)
    (res / "negative.json").write_text(json.dumps(results, indent=1) + "\n")
    lines = ["# Negative tests", "",
             "Each mutated certificate must fail to check (the original must check).", "",
             "| circuit | mutation | change | Lean exit | theorems that fail | as expected |",
             "|---|---|---|---|---|---|"]
    lines += ["| %s | %s | %s | %d | %s | %s |" % (r["circuit"], r["mutation"], r["change"], r["lean_rc"],
                                                 ", ".join(r["failing_theorems"]) or "-",
                                                 "yes" if r["as_expected"] else "**NO**") for r in results]
    (res / "negative.md").write_text("\n".join(lines) + "\n")
    bad = [r for r in results if not r["as_expected"]]
    print("%d/%d as expected" % (len(results) - len(bad), len(results)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
