#!/usr/bin/env python3
"""Write a Lean certificate for one XOR circuit: python3 gen_cert.py [options] CIRCUIT [MATRIX]

Inputs (Python 3.12 standard library only):
  CIRCUIT.circ.txt / .ncff  NIST circuit file format (XOR, and XNOR for affine maps); MATRIX is the
                            NIST matrix file (.mat.txt).  The claim G@D is read from the file name
                            (...-xor<G>-depth<D>.circ.txt, or g<G>-d<D>-... for engine records)
                            unless --gates/--depth are given.
  RECORD.json               an XORFlux v9 engine record (gates, outputSignals, gateCount, depth);
                            MATRIX is then the target snapshot JSON (targets/<key>.json: input_count,
                            rows) or a .mat.txt.  The record's .ncff sidecar, when present, is
                            embedded as its source file.

Output: a .lean file (default: stdout) with
  <name>_circuit, <name>_matrix   the circuit and the matrix as Lean literals,
  <name>_correct                  theorem: Certified <name>_circuit <name>_matrix G D
                                  (the circuit computes the matrix, has G gates, depth D),
                                  proved by evaluating the checker in the kernel (decide +kernel),
                                  or with --native by native_decide (weaker: trusts the compiler),
  <name>_source                   theorem: Lean's own parsers (XorCert/Parse.lean), run in the
                                  kernel on the source files' bytes (embedded as hex literals,
                                  7 bytes each),
                                  give exactly those two literals (when the sources are text files
                                  in NIST format),
  <name>_file                     the two combined: the circuit *in the file* computes the matrix
                                  *in the file*, with G gates and depth D.

This script is not trusted: it only translates.  If it mistranslated a file, <name>_source would
fail to check.  What it does check itself is reported in the header comment of the output (file
hashes; for records, the target's matrix_sha256).
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

NAME_CIRC = re.compile(r"-xor(\d+)-depth(\d+)\.circ\.txt$")
NAME_RECORD = re.compile(r"^g(\d+)-d(\d+)-")


# ---- parsing (mirrors XorCert/Parse.lean; a mismatch makes <name>_source fail) ----------------

def lex(text):
    lines = []
    for raw in text.split("\n"):
        line = re.split(r"[%#]", raw, maxsplit=1)[0]
        toks = line.replace("\t", " ").replace("\r", " ").split(" ")
        toks = [t for t in toks if t]
        if toks:
            lines.append(toks)
    return lines


def expand(tokens):
    names = []
    for t in tokens:
        if ":" in t:
            left, right = t.split(":", 1)
            ml = re.fullmatch(r"([A-Za-z]+)(0|[1-9][0-9]*)", left)
            mr = re.fullmatch(r"([A-Za-z]+)(0|[1-9][0-9]*)", right)
            if not ml or not mr or ml[1] != mr[1] or int(ml[2]) > int(mr[2]):
                raise ValueError("bad name range " + t)
            names += [ml[1] + str(i) for i in range(int(ml[2]), int(mr[2]) + 1)]
        else:
            names.append(t)
    return names


def parse_circuit_text(text):
    """(n, gates, outputs, xnor) from NIST circuit file text (outputs: signal indices)."""
    phase, inputs, outputs = 0, None, None
    table, gates, xnor = {}, [], []
    for line in lex(text):
        if phase == 0:
            if line == ["begin", "SLP"]:
                if inputs is None:
                    raise ValueError("begin SLP before Inputs:")
                for i, name in enumerate(inputs):
                    if name in table:
                        raise ValueError("repeated input " + name)
                    table[name] = i
                phase = 1
            elif line[0] == "Inputs:":
                if inputs is not None:
                    raise ValueError("two Inputs: lines")
                inputs = expand(line[1:])
            elif line[0] == "Outputs:":
                if outputs is not None:
                    raise ValueError("two Outputs: lines")
                outputs = expand(line[1:])
        elif phase == 1:
            if line == ["end", "SLP"]:
                phase = 2
                continue
            if len(line) != 4 or line[0] not in ("XOR", "XNOR"):
                raise ValueError("not an XOR/XNOR gate: " + " ".join(line))
            op, z, a, b = line
            if z in table or a not in table or b not in table:
                raise ValueError("gate redefines a signal or reads an undefined one: " + " ".join(line))
            if op == "XNOR":
                xnor.append(len(gates))
            gates.append((table[a], table[b]))
            table[z] = len(inputs) + len(gates) - 1
        else:
            if line != ["end", "circuit"]:
                raise ValueError("unexpected line after end SLP: " + " ".join(line))
    if phase != 2 or outputs is None:
        raise ValueError("no complete SLP / Outputs:")
    missing = [o for o in outputs if o not in table]
    if missing:
        raise ValueError("output never defined: " + missing[0])
    return len(inputs), gates, [table[o] for o in outputs], xnor


def parse_matrix_text(text):
    """(n, rows, consts) from NIST matrix text; consts is [] for a linear map."""
    nums = []
    for line in lex(text):
        for t in line:
            if not re.fullmatch(r"0|[1-9][0-9]*", t):
                raise ValueError("not a number: " + t)
            nums.append(int(t))
    if len(nums) < 3 or nums[0] != 1:
        raise ValueError("matrix file must start with 1 R C")
    r, c = nums[1], nums[2]
    bits = nums[3:]
    if len(bits) not in (r * c, r * c + r) or any(b not in (0, 1) for b in bits):
        raise ValueError("not an R x C 0/1 matrix with optional R constants")
    rows = [sum(bits[i * c + j] << j for j in range(c)) for i in range(r)]
    consts = [bool(b) for b in bits[r * c:]]
    return c, rows, (consts if any(consts) else [])


def matrix_sha256(n, rows):
    """xorflux9's target hash (core/circuit.py)."""
    packed = json.dumps({"input_count": n, "rows": list(rows)}, sort_keys=True,
                        separators=(",", ":")).encode()
    return hashlib.sha256(packed).hexdigest()


# ---- Lean output -------------------------------------------------------------------------------

def ident(name):
    s = re.sub(r"[^A-Za-z0-9_]", "_", name)
    return s if re.match(r"[A-Za-z_]", s) else "c_" + s


def chunked(items, per_line, indent):
    lines = []
    for i in range(0, len(items), per_line):
        lines.append(indent + ", ".join(items[i:i + per_line]))
    return (",\n").join(lines)


def lean_circuit(n, gates, outputs, xnor):
    g = chunked(["(%d, %d)" % p for p in gates], 10, "      ")
    o = chunked(["none" if x is None or x < 0 else "some %d" % x for x in outputs], 12, "      ")
    s = "{ n := %d,\n    gates := [\n%s],\n    outputs := [\n%s]" % (n, g, o)
    if xnor:
        s += ",\n    xnor := [%s]" % ", ".join(map(str, xnor))
    return s + " }"


def lean_matrix(n, rows, consts):
    width = (n + 3) // 4
    r = chunked(["0x%0*x" % (width, x) for x in rows], max(1, 64 // (width + 4)), "      ")
    s = "{ n := %d,\n    rows := [\n%s]" % (n, r)
    if consts:
        s += ",\n    consts := [%s]" % ", ".join("true" if c else "false" for c in consts)
    return s + " }"


def file_chunks(data):
    """The file as Lean literals (XorCert.Parse.fileBytes): 7-byte chunks, each 0x01 + its hex."""
    return ["0x01" + data[i:i + 7].hex() for i in range(0, len(data), 7)]


def lines_lit(data):
    ch = file_chunks(data)
    rows = [", ".join(ch[i:i + 6]) for i in range(0, len(ch), 6)]
    return "[\n    " + ",\n    ".join(rows) + "]"


def render(name, n, gates, outputs, xnor, mrows_n, rows, consts, G, D, *, sources, notes,
           native=False):
    """The certificate text.  ``sources``: None or (circuit bytes, matrix bytes or None)."""
    nm = ident(name)
    out = ["import XorCert", "", "/-!", "# Certificate: `%s`" % name, ""]
    out += notes
    out += ["", "Proof method: " + ("`native_decide` -- WEAKER: trusts the Lean compiler and "
                                     "adds the axiom `Lean.ofReduceBool`" if native else
                                     "`decide +kernel` -- the checker is evaluated by the kernel"),
            "-/", "", "open XorCert", "", "set_option maxRecDepth 100000", ""]
    out += ["/-- The circuit (gate `k` defines signal `n + k`; outputs are signal indices). -/",
            "def %s_circuit : Circuit :=" % nm, "  " + lean_circuit(n, gates, outputs, xnor), "",
            "/-- The matrix (row `r` as a mask: bit `j` = coefficient of input `j`). -/",
            "def %s_matrix : Matrix :=" % nm, "  " + lean_matrix(mrows_n, rows, consts), ""]
    tactic = "native_decide" if native else "decide +kernel"
    out += ["/-- `%s` computes the matrix, with exactly %d gates and depth exactly %d. -/" % (name, G, D),
            "theorem %s_correct : Certified %s_circuit %s_matrix %d %d :=" % (nm, nm, nm, G, D),
            "  check_sound _ _ _ _ (by %s)" % tactic, ""]
    if sources is not None:
        cb, mb = sources
        out += ["/-- The circuit source file, byte for byte, in 7-byte chunks: each chunk is `0x01`",
                "followed by its bytes in hex (`Parse.fileBytes`). -/",
                "def %s_circuitFile : List Nat := %s" % (nm, lines_lit(cb)), ""]
        if mb is not None:
            out += ["/-- The matrix source file, byte for byte, in 7-byte chunks. -/",
                    "def %s_matrixFile : List Nat := %s" % (nm, lines_lit(mb)), "",
                    "/-- Lean's parsers, evaluated by the kernel, read the two literals above from the files. -/",
                    "theorem %s_source :" % nm,
                    "    Parse.parseCircuit %s_circuitFile = some %s_circuit ∧" % (nm, nm),
                    "    Parse.parseMatrix %s_matrixFile = some %s_matrix := by" % (nm, nm),
                    "  %s" % ("native_decide" if native else "decide +kernel"), "",
                    "/-- The circuit in the circuit file computes the matrix in the matrix file, "
                    "with %d gates and depth %d. -/" % (G, D),
                    "theorem %s_file : ∃ c m," % nm,
                    "    Parse.parseCircuit %s_circuitFile = some c ∧" % nm,
                    "    Parse.parseMatrix %s_matrixFile = some m ∧" % nm,
                    "    Certified c m %d %d :=" % (G, D),
                    "  ⟨_, _, %s_source.1, %s_source.2, %s_correct⟩" % (nm, nm, nm), ""]
        else:
            out += ["/-- Lean's parser, evaluated by the kernel, reads the circuit literal from the file. -/",
                    "theorem %s_source : Parse.parseCircuit %s_circuitFile = some %s_circuit := by"
                    % (nm, nm, nm),
                    "  %s" % ("native_decide" if native else "decide +kernel"), "",
                    "/-- The circuit in the circuit file computes the matrix literal, with %d gates and depth %d. -/"
                    % (G, D),
                    "theorem %s_file : ∃ c," % nm,
                    "    Parse.parseCircuit %s_circuitFile = some c ∧" % nm,
                    "    Certified c %s_matrix %d %d :=" % (nm, G, D),
                    "  ⟨_, %s_source, %s_correct⟩" % (nm, nm), ""]
    out += ["#print axioms %s_correct" % nm]
    if sources is not None:
        out += ["#print axioms %s_file" % nm]
    return "\n".join(out) + "\n"


# ---- inputs ------------------------------------------------------------------------------------

def sha(data):
    return hashlib.sha256(data).hexdigest()


def from_circ(circ_path, mat_path, G=None, D=None):
    """Certificate data for a NIST circuit file and matrix file."""
    cb = circ_path.read_bytes()
    n, gates, outputs, xnor = parse_circuit_text(cb.decode("ascii"))
    m = re.search(NAME_CIRC, circ_path.name) or NAME_RECORD.match(circ_path.name)
    if G is None or D is None:
        if not m:
            raise ValueError("no G@D in the file name; give --gates and --depth")
        G = int(m[1]) if G is None else G
        D = int(m[2]) if D is None else D
    name = circ_path.name
    for suf in (".circ.txt", ".ncff", ".txt"):
        if name.endswith(suf):
            name = name[:-len(suf)]
            break
    notes = ["Source files (embedded below byte for byte; their SHA-256):",
             "* circuit `%s`: %d bytes, sha256 `%s`" % (circ_path.name, len(cb), sha(cb))]
    if mat_path.name.endswith(".json"):
        mn, rows, consts, mnotes = target_json(mat_path)
        notes += mnotes
        mb = None
    else:
        mb = mat_path.read_bytes()
        mn, rows, consts = parse_matrix_text(mb.decode("ascii"))
        notes.append("* matrix `%s`: %d bytes, sha256 `%s`" % (mat_path.name, len(mb), sha(mb)))
    notes.append("* claim: %d gates, depth %d (%s)" % (G, D, "from the file name" if m else "given"))
    return dict(name=name, n=n, gates=gates, outputs=outputs, xnor=xnor, mn=mn, rows=rows,
                consts=consts, G=G, D=D, sources=(cb, mb), notes=notes)


def target_json(path):
    t = json.loads(path.read_text())
    n, rows = t["input_count"], [int(r) for r in t["rows"]]
    notes = ["* matrix: target snapshot `%s` (JSON; not embedded, translated by the generator)"
             % path.name]
    digest = matrix_sha256(n, rows)
    if t.get("matrix_sha256") not in (None, digest):
        raise ValueError("%s: matrix_sha256 does not match its rows" % path)
    notes.append("  matrix_sha256 `%s` (checked by the generator against the snapshot)" % digest)
    if any(t.get("affine_output_constants") or []):
        notes.append("  the target has affine output constants; the engine certifies, and this "
                     "certificate states, the LINEAR PART only")
    return n, rows, [], notes


def from_record(rec_path, target_path, G=None, D=None):
    """Certificate data for an engine record JSON and its target (snapshot JSON or .mat.txt)."""
    rec = json.loads(rec_path.read_text())
    n = rec.get("inputCount", rec.get("input_count", rec.get("n_inputs")))
    gates = [tuple(g) for g in rec["gates"]]
    outputs = rec.get("outputSignals", rec.get("outputs"))
    if isinstance(outputs, dict):
        outputs = [outputs[str(i)] for i in range(len(outputs))]
    if outputs is None:
        raise ValueError("record has no outputSignals")
    G = rec["gateCount"] if G is None else G
    D = rec["depth"] if D is None else D
    m = NAME_RECORD.match(rec_path.name)
    if m and (int(m[1]), int(m[2])) != (rec["gateCount"], rec["depth"]):
        raise ValueError("record file name and gateCount/depth disagree")
    name = rec_path.stem
    if target_path.name.endswith(".json"):
        mn, rows, consts, mnotes = target_json(target_path)
    else:
        mn, rows, consts = parse_matrix_text(target_path.read_text())
        mnotes = ["* matrix `%s`" % target_path.name]
    meta = rec.get("metadata", {})
    if meta.get("matrix_sha256") and meta["matrix_sha256"] != matrix_sha256(mn, rows):
        raise ValueError("record metadata matrix_sha256 differs from the target's")
    rb = rec_path.read_bytes()
    notes = ["* record `%s`: %d bytes, sha256 `%s` (JSON; translated by the generator)"
             % (rec_path.name, len(rb), sha(rb))]
    if meta.get("matrix_sha256"):
        notes.append("  record metadata matrix_sha256 `%s` matches the target" % meta["matrix_sha256"])
    notes += mnotes
    sources = None
    ncff = rec_path.with_suffix(".ncff")
    if ncff.is_file() and all(o is not None and o >= 0 for o in outputs):
        cb = ncff.read_bytes()
        # the sidecar must be the same circuit; otherwise do not claim a source link
        if parse_circuit_text(cb.decode("ascii")) == (n, gates, list(outputs), []):
            sources = (cb, None)
            notes.append("* NCFF sidecar `%s`: %d bytes, sha256 `%s` (embedded below)"
                         % (ncff.name, len(cb), sha(cb)))
        else:
            notes.append("* NCFF sidecar `%s` differs from the JSON: not embedded" % ncff.name)
    notes.append("* claim: %d gates, depth %d (record gateCount/depth)" % (G, D))
    return dict(name=name, n=n, gates=gates, outputs=outputs, xnor=[], mn=mn, rows=rows,
                consts=consts, G=G, D=D, sources=sources, notes=notes)


def build(circuit, matrix, G=None, D=None, native=False, name=None):
    circuit, matrix = Path(circuit), Path(matrix)
    if circuit.name.endswith(".json"):
        d = from_record(circuit, matrix, G, D)
    else:
        d = from_circ(circuit, matrix, G, D)
    if name:
        d["name"] = name
    text = render(d["name"], d["n"], d["gates"], d["outputs"], d["xnor"], d["mn"], d["rows"],
                  d["consts"], d["G"], d["D"], sources=d["sources"], notes=d["notes"], native=native)
    return d, text


def main(argv):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("circuit")
    ap.add_argument("matrix", nargs="?", help="matrix file (default: the single *.mat.txt next to "
                    "a .circ.txt, or targets/<key>.json of a record's run)")
    ap.add_argument("-o", "--output")
    ap.add_argument("--gates", type=int)
    ap.add_argument("--depth", type=int)
    ap.add_argument("--name")
    ap.add_argument("--native", action="store_true",
                    help="prove with native_decide (weaker; adds Lean.ofReduceBool)")
    a = ap.parse_args(argv)
    circ = Path(a.circuit)
    mat = a.matrix
    if mat is None:
        if circ.name.endswith(".json"):
            rec = json.loads(circ.read_text())
            key = rec["metadata"]["target"]
            mat = circ.parents[3] / "targets" / (key + ".json")
        else:
            mats = sorted(circ.parent.glob("*.mat.txt"))
            if len(mats) != 1:
                ap.error("give the matrix file")
            mat = mats[0]
    _, text = build(circ, mat, a.gates, a.depth, a.native, a.name)
    if a.output:
        Path(a.output).parent.mkdir(parents=True, exist_ok=True)
        Path(a.output).write_text(text)
    else:
        sys.stdout.write(text)


if __name__ == "__main__":
    main(sys.argv[1:])
