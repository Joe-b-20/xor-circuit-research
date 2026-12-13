"""Second check of every circuit, independent of check.py: python3 circuits/crosscheck.py [FILE_OR_DIR ...]

check.py checks each circuit with its own library (boolcirc/). This script checks every circuit
again with code that shares nothing with it: the independent verifier
search/nonlinear/boolflux/independent/verify.py (written from a specification, standard library
only) parses every file and computes its metrics, and the evaluation below is this file's own.
It also checks what check.py takes on trust: that each map file is the map NIST's circuits compute.

Every circuit file (*.circ.txt outside logs/):
  - verify.py must parse it (each wire assigned once, operands defined earlier, known gates,
    every output assigned); no dead gates.
  - Linear map (folder with one *.mat.txt): only XOR and XNOR gates; evaluated bit-sliced on the
    zero vector and the unit vectors, each output must equal its matrix row and constant; gates
    and depth must match the file name (-xor<G>-depth<D>).
  - Boolean circuit (aes-sbox*, aes-invsbox*): verify.py's exhaustive truth table must equal the
    S-box, its inverse, or the two with a direction bit, computed by verify.py from FIPS 197, in
    the bit order the files document (first input and first output most significant; check.py
    accepts any order); A, AD, G, GD, X, Y and the NOT count must match the file name.

Every map file (*.mat.txt): it must equal the map computed by each of NIST's circuits for that map
in search/linear/seeds/<map>/; aes-mixcolumns, which has none there, must be the inverse of
aes-invmixcolumns (whose map NIST's circuits confirm). A map with neither is reported, not failed.

Exit status 1 if anything fails. Standard library only.
"""
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent
REPO = ROOT.parent
SEEDS = REPO / "search" / "linear" / "seeds"
sys.path.insert(0, str(REPO / "search" / "nonlinear" / "boolflux" / "independent"))

import verify as V  # noqa: E402  (independent verifier; imports nothing from this repository)

LINEAR_NAME = re.compile(r"-xor(\d+)-depth(\d+)\.circ\.txt$")
BOOL_NAME = re.compile(r"-a(\d+)-ad(\d+)-g(\d+)-gd(\d+)-xx(n?)(\d+)-(\d+)(?:-(\d+))?\.circ\.txt$")
INVERSE_OF = {"aes-mixcolumns": "aes-invmixcolumns"}


# ---- maps ----------------------------------------------------------------------------------

def read_map(path):
    """(rows, consts, n_cols): row i as an int with bit j = coefficient of x_j."""
    words = []
    for line in path.read_text().splitlines():
        words += re.split(r"[%#]", line, maxsplit=1)[0].split()
    nums = [int(w) for w in words]
    if nums[0] != 1:
        raise ValueError("first number is %d, not 1" % nums[0])
    r, c = nums[1], nums[2]
    bits = nums[3:]
    if len(bits) not in (r * c, r * c + r) or any(b not in (0, 1) for b in bits):
        raise ValueError("not a %dx%d 0/1 matrix (with optional %d constants)" % (r, c, r))
    rows = [sum(bits[i * c + j] << j for j in range(c)) for i in range(r)]
    return rows, (bits[r * c:] or [0] * r), c


def affine_of(n, gates, outputs):
    """Evaluate a gate list on the zero vector and the n unit vectors at once (bit k of a wire's
    value is its value on unit vector e_k, bit n its value on 0) and read off (rows, consts).
    gates: (op, out, a, b) with op XOR or XNOR; wires named by anything hashable; inputs 0..n-1."""
    full = (1 << (n + 1)) - 1
    val = {j: 1 << j for j in range(n)}
    val["0"], val["1"] = 0, full
    for op, out, a, b in gates:
        v = val[a] ^ val[b]
        val[out] = (full ^ v) if op == "XNOR" else v
    rows, consts = [], []
    for o in outputs:
        w = val[o]
        c = (w >> n) & 1
        rows.append((w ^ (full if c else 0)) & ((1 << n) - 1))
        consts.append(c)
    return rows, consts


def nist_map(seed):
    """(rows, consts) computed by one of NIST's circuits in search/linear/seeds (signals 0..n-1 are
    the inputs, signal n + k is gate k, every gate an XOR)."""
    d = json.loads(seed.read_text())
    n = d["inputCount"]
    gates = [("XOR", n + k, a, b) for k, (a, b) in enumerate(d["gates"])]
    rows, consts = affine_of(n, gates, d["outputSignals"])
    extra = d.get("affine_output_constants") or [0] * len(rows)
    return rows, [c ^ e for c, e in zip(consts, extra)], n


def gf2_product(a, b, n):
    """Rows of A·B for square n x n matrices given as row masks."""
    out = []
    for ra in a:
        r = 0
        for j in range(n):
            if ra >> j & 1:
                r ^= b[j]
        out.append(r)
    return out


def _stacked(root):
    """aes-mc-invmc-combined: the rows of aes-mixcolumns, then those of aes-invmixcolumns."""
    text = "the rows of aes-mixcolumns followed by those of aes-invmixcolumns"
    try:
        r1, c1, n1 = read_map(root / "aes-mixcolumns" / "aes-mixcolumns.mat.txt")
        r2, c2, n2 = read_map(root / "aes-invmixcolumns" / "aes-invmixcolumns.mat.txt")
    except (OSError, ValueError, IndexError):
        return text, None
    return text, (r1 + r2, c1 + c2, n1) if n1 == n2 else None


def _kuznyechik_l(root):
    """kuznyechik-l-step: the linear function l of GOST R 34.12-2015 (RFC 7801, section 4.2),
    16 bytes to 1 byte over GF(2^8) mod x^8+x^7+x^6+x+1; x_(8k+r) is bit r (LSB=0) of byte
    a_(15-k), y_r is bit r of the result."""
    coef = [148, 32, 133, 16, 194, 192, 1, 251, 1, 192, 194, 16, 133, 32, 148, 1]
    rows = [0] * 8
    for k, c in enumerate(coef):
        for bit in range(8):
            a, b, v = c, 1 << bit, 0
            while b:
                if b & 1:
                    v ^= a
                a <<= 1
                if a & 0x100:
                    a ^= 0x1C3
                b >>= 1
            for r in range(8):
                if v >> r & 1:
                    rows[r] |= 1 << (8 * k + bit)
    return "the function l of GOST R 34.12-2015 (RFC 7801)", (rows, [0] * 8, 128)


DEFINED = {"aes-mc-invmc-combined": _stacked, "kuznyechik-l-step": _kuznyechik_l}


def check_map(mat):
    """(problems, notes) for one *.mat.txt."""
    name = mat.name[:-len(".mat.txt")]
    try:
        rows, consts, n = read_map(mat)
    except (ValueError, IndexError) as e:
        return ["cannot read: %s" % e], []
    seeds = sorted((SEEDS / name).glob("nist-*.json"))
    problems, notes = [], []
    for s in seeds:
        r2, c2, n2 = nist_map(s)
        if (r2, c2, n2) != (rows, consts, n):
            bad = [i for i in range(max(len(rows), len(r2)))
                   if i >= len(rows) or i >= len(r2) or (rows[i], consts[i]) != (r2[i], c2[i])]
            problems.append("differs from the map of NIST's circuit %s (rows %s)"
                            % (shown(s), bad[:8]))
    if seeds:
        notes.append("equals the map of %d NIST circuit%s" % (len(seeds), "s" * (len(seeds) > 1)))
    elif name in INVERSE_OF:
        other = mat.parent.parent / INVERSE_OF[name] / (INVERSE_OF[name] + ".mat.txt")
        try:
            r2, c2, n2 = read_map(other)
        except (OSError, ValueError, IndexError) as e:
            return ["cannot read %s, whose inverse it must be: %s" % (shown(other), e)], []
        ident = [1 << i for i in range(n)]
        if n2 != n or len(rows) != n or len(r2) != n or any(consts) or any(c2) \
                or gf2_product(rows, r2, n) != ident or gf2_product(r2, rows, n) != ident:
            problems.append("is not the inverse of %s" % shown(other))
        else:
            notes.append("is the inverse of %s" % shown(other))
    elif name in DEFINED:
        text, want = DEFINED[name](mat.parent.parent)
        if want is None:
            return ["cannot rebuild the map from %s" % text], []
        if (rows, consts, n) != want:
            problems.append("is not %s" % text)
        else:
            notes.append("is %s" % text)
    else:
        notes.append("no NIST circuit to compare the map with")
    return problems, notes


# ---- circuits ------------------------------------------------------------------------------

def parse(path):
    try:
        return V.parse_file(str(path)), []
    except V.CircuitError as e:
        return None, ["verify.py cannot parse it: %s" % "; ".join(e.errors)]
    except (OSError, UnicodeDecodeError) as e:
        return None, ["cannot read: %s" % e]


def check_linear(path, mat):
    c, problems = parse(path)
    if c is None:
        return problems
    rows, consts, n = read_map(mat)
    met = V.compute_metrics(c)
    other = sorted(set(met["counts"]) - {"XOR", "XNOR"})
    if other:
        return ["gates other than XOR/XNOR: %s" % ", ".join(other)]
    if met["dead"]:
        problems.append("%d dead gates" % met["dead"])
    if len(c.inputs) != n or len(c.outputs) != len(rows):
        return problems + ["%d inputs, %d outputs; the map is %dx%d"
                           % (len(c.inputs), len(c.outputs), len(rows), n)]
    index = {w: j for j, w in enumerate(c.inputs)}
    gates = [(g.op, g.out, index.get(g.args[0], g.args[0]), index.get(g.args[1], g.args[1]))
             for g in c.gates]
    r2, c2 = affine_of(n, gates, [index.get(o, o) for o in c.outputs])
    wrong = [c.outputs[i] for i in range(len(rows)) if (r2[i], c2[i]) != (rows[i], consts[i])]
    if wrong:
        problems.append("outputs not equal to their matrix rows: %s" % " ".join(wrong[:8]))
    m = LINEAR_NAME.search(path.name)
    have = (met["G"], met["GD"])
    if not m or tuple(map(int, m.groups())) != have:
        problems.append("file name says %s, circuit has %d gates, depth %d"
                        % (m.groups() if m else "nothing", *have))
    return problems


def boolean_function(path):
    name = path.name.lower()
    if name.startswith("aes-sbox-sel"):
        return 9, 8, V.aes_sbox() + V.aes_inv_sbox()      # direction bit first: c = 0 S-box, 1 inverse
    if name.startswith("aes-invsbox"):
        return 8, 8, V.aes_inv_sbox()
    if name.startswith("aes-sbox"):
        return 8, 8, V.aes_sbox()
    return None


def check_boolean(path):
    fn = boolean_function(path)
    if fn is None:
        return ["not a linear map folder and no Boolean function known for this name"]
    c, problems = parse(path)
    if c is None:
        return problems
    res = V.verify_circuit(c, fn, in_order="msb", out_order="msb")
    problems += res["errors"]
    met = res["metrics"]
    if met["dead"]:
        problems.append("%d dead gates" % met["dead"])
    m = BOOL_NAME.search(path.name)
    if not m:
        return problems + ["no metrics in the file name"]
    a, ad, g, gd, n_flag, xx, y, nots = m.groups()
    want = {"A": int(a), "AD": int(ad), "G": int(g), "GD": int(gd), "Y": int(y),
            "NOT": int(nots or 0), "X": int(xx) - int(nots or 0)}
    if bool(n_flag) != (nots is not None):
        problems.append("file name: -xxn needs a NOT count and -xx none")
    counts = met["counts"]
    have = {"A": met["A"], "AD": met["AD"], "G": met["G"], "GD": met["GD"], "X": met["XX"],
            "Y": counts.get("XNOR", 0), "NOT": counts.get("NOT", 0)}
    problems += ["%s: name says %d, circuit has %d" % (k, want[k], have[k])
                 for k in want if want[k] != have[k]]
    other = sorted(set(counts) - {"AND", "XOR", "XNOR", "NOT"})
    if other:
        problems.append("gates other than AND/XOR/XNOR/NOT: %s" % ", ".join(other))
    return problems


# ---- driver --------------------------------------------------------------------------------

def collect(args):
    files = []
    for a in args:
        p = pathlib.Path(a)
        if p.is_dir():
            files += sorted(f for f in p.rglob("*") if f.name.endswith((".circ.txt", ".mat.txt"))
                            and "logs" not in f.relative_to(p).parts[:-1])
        elif p.is_file():
            files.append(p)
        else:
            files.append(p)                     # reported as missing below
    return files


def shown(p):
    """A path relative to circuits/ or the repository where it is inside them."""
    p = p.resolve()
    for base in (ROOT, REPO):
        if p.is_relative_to(base):
            return p.relative_to(base)
    return p


def main(args):
    files = collect(args or [ROOT])
    tally = {"map": [0, 0], "linear": [0, 0], "Boolean": [0, 0]}     # [checked, failing]
    unconfirmed = []
    for f in files:
        if not f.is_file():
            print("FAIL %s: no such file or folder" % f)
            tally["linear"][0] += 1; tally["linear"][1] += 1
            continue
        notes = []
        if f.name.endswith(".mat.txt"):
            kind = "map"
            problems, notes = check_map(f)
            if any(n.startswith("no NIST") for n in notes):
                unconfirmed.append(f)
        else:
            mats = sorted(f.parent.glob("*.mat.txt"))
            if len(mats) > 1:
                kind, problems = "linear", ["several *.mat.txt in the folder"]
            elif mats:
                kind, problems = "linear", check_linear(f, mats[0])
            else:
                kind, problems = "Boolean", check_boolean(f)
        tally[kind][0] += 1
        tally[kind][1] += bool(problems)
        print("%s %s%s" % ("FAIL" if problems else "ok  ", shown(f),
                           ("  (" + "; ".join(notes) + ")") if notes else ""))
        for p in problems:
            print("      " + p)
    total = sum(t[0] for t in tally.values()); bad = sum(t[1] for t in tally.values())
    print("%d/%d ok (%s)" % (total - bad, total, ", ".join(
        "%s %d/%d" % (k + (" files" if k == "map" else " circuits"), t[0] - t[1], t[0])
        for k, t in tally.items())))
    if unconfirmed:
        print("maps with no NIST circuit to compare with: "
              + " ".join(str(shown(u)) for u in unconfirmed))
    return 1 if bad or not total else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
