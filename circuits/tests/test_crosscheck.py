"""crosscheck.py must pass every published file and fail each kind of broken one:
python3 -m unittest discover -s circuits/tests -t circuits"""
import contextlib
import io
import pathlib
import re
import shutil
import sys
import tempfile
import unittest

CIRCUITS = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CIRCUITS))

import crosscheck as X  # noqa: E402

SBOX = CIRCUITS / "aes-sbox" / "aes-sbox-a28-ad4-g129-gd25-xx101-47.circ.txt"
INV = next(iter(sorted((CIRCUITS / "aes-invsbox").glob("*.circ.txt"))))
SEL = next(iter(sorted((CIRCUITS / "aes-sbox-sel").glob("*.circ.txt"))))
JOLTIK = CIRCUITS / "joltik"


def run(*paths):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        rc = X.main([str(p) for p in paths])
    return rc, out.getvalue()


class Published(unittest.TestCase):
    def test_every_file_passes(self):
        rc, out = run(CIRCUITS)
        self.assertEqual(rc, 0, "\n".join(l for l in out.splitlines() if not l.startswith("ok")))
        self.assertNotIn("no NIST circuit", out)            # every map is confirmed

    def test_counts(self):
        _, out = run(CIRCUITS)
        m = re.search(r"map files (\d+)/\d+, linear circuits (\d+)/\d+, Boolean circuits (\d+)/", out)
        self.assertTrue(m and all(int(g) > 0 for g in m.groups()), out[-300:])


class Broken(unittest.TestCase):
    """Each test copies files into a temporary folder of the same name, breaks one thing and expects FAIL."""

    def setUp(self):
        self.tmp = pathlib.Path(tempfile.mkdtemp())
        self.addCleanup(shutil.rmtree, self.tmp)

    def copy(self, src, name=None, edit=None):
        d = self.tmp / src.parent.name
        d.mkdir(exist_ok=True)
        dst = d / (name or src.name)
        text = src.read_text()
        if edit:
            new = edit(text)
            self.assertNotEqual(new, text, "edit changed nothing")
            text = new
        dst.write_text(text)
        return dst

    def assertFails(self, *paths, says=None):
        rc, out = run(*paths)
        self.assertEqual(rc, 1, out)
        if says:
            self.assertIn(says, out)

    def assertPasses(self, *paths):
        rc, out = run(*paths)
        self.assertEqual(rc, 0, out)

    # Boolean
    def test_copies_pass(self):
        for f in (SBOX, INV, SEL):
            self.assertPasses(self.copy(f))

    def test_gate_type_changed(self):
        f = self.copy(SBOX, edit=lambda t: re.sub(r"^(\s*)AND ", r"\1XOR ", t, count=1, flags=re.M))
        self.assertFails(f, says="function mismatch")

    def test_operand_changed(self):
        def edit(t):
            m = re.search(r"^(\s*XOR \S+ )(\S+)( \S+)$", t, re.M)
            other = "U3" if m.group(2) != "U3" else "U4"
            return t[:m.start(2)] + other + t[m.end(2):]
        self.assertFails(self.copy(SBOX, edit=edit))

    def test_reversed_bit_order(self):
        # the same gates with the inputs and outputs declared in reverse order: the S-box in another
        # bit order, which the pinned order must refuse
        f = self.copy(SBOX, edit=lambda t: t.replace("Inputs: U0:U7", "Inputs: U7:U0")
                      .replace("Outputs: S0:S7", "Outputs: S7:S0"))
        self.assertFails(f, says="function mismatch")

    def test_wrong_name(self):
        self.assertFails(self.copy(SBOX, name=SBOX.name.replace("-g129-", "-g128-")),
                         says="G: name says 128")
        self.assertFails(self.copy(SBOX, name=SBOX.name.replace("-xx101-47", "-xx101-46")),
                         says="Y: name says 46")

    def test_dead_gate(self):
        f = self.copy(SBOX, edit=lambda t: re.sub(r"^(\s*end SLP)", r"XOR deadwire U0 U1\n\1", t,
                                                  count=1, flags=re.M))
        self.assertFails(f, says="dead gates")

    def test_unparsable(self):
        f = self.copy(SBOX, edit=lambda t: re.sub(r"^(\s*end SLP)", r"FOO z U0 U1\n\1", t,
                                                  count=1, flags=re.M))
        self.assertFails(f, says="cannot parse")

    def test_sel_halves_swapped(self):
        # the direction bit complemented (S-box for c = 1, inverse for c = 0) must fail
        def edit(t):
            head, body = t.split("begin SLP", 1)
            body = re.sub(r"^((?:XOR|XNOR|AND) \S+ .*)$",
                          lambda m: re.sub(r"(?<= )c(?= |$)", "cbar", m.group(1)), body, flags=re.M)
            return head + "begin SLP\nNOT cbar c" + body
        self.assertFails(self.copy(SEL, edit=edit), says="function mismatch")

    # linear
    def test_linear_copy_passes(self):
        files = [self.copy(f) for f in sorted(JOLTIK.glob("*.txt"))]
        self.assertPasses(*files)

    def linear(self, edit=None, name=None):
        self.copy(JOLTIK / "joltik.mat.txt")
        circ = sorted(JOLTIK.glob("*.circ.txt"))[0]
        return self.copy(circ, name=name, edit=edit)

    def test_linear_operand_changed(self):
        def edit(t):
            m = re.search(r"^(XOR \S+ )(x\d+)( \S+)$", t, re.M)
            other = "x0" if m.group(2) != "x0" else "x1"
            return t[:m.start(2)] + other + t[m.end(2):]
        self.assertFails(self.linear(edit), says="not equal to their matrix rows")

    def test_linear_and_gate(self):
        self.assertFails(self.linear(lambda t: re.sub(r"^XOR ", "AND ", t, count=1, flags=re.M)),
                         says="other than XOR")

    def test_linear_unknown_line(self):
        # check.py skips lines it does not recognise; crosscheck.py must refuse them
        self.assertFails(self.linear(lambda t: re.sub(r"^(end SLP)", r"XRO t999 x0 x1\n\1", t,
                                                      count=1, flags=re.M)), says="cannot parse")

    def test_linear_wrong_name(self):
        circ = sorted(JOLTIK.glob("*.circ.txt"))[0]
        g, d = map(int, X.LINEAR_NAME.search(circ.name).groups())
        self.assertFails(self.linear(name=circ.name.replace("-xor%d-" % g, "-xor%d-" % (g - 1))),
                         says="file name says")

    def test_map_bit_flipped(self):
        def edit(t):
            lines = t.splitlines()
            k = next(i for i, l in enumerate(lines) if set(l.split()) <= {"0", "1"} and len(l.split()) > 2)
            w = lines[k].split()
            w[0] = "1" if w[0] == "0" else "0"
            lines[k] = " ".join(w)
            return "\n".join(lines) + "\n"
        mat = self.copy(JOLTIK / "joltik.mat.txt", edit=edit)
        self.assertFails(mat, says="differs from the map of NIST's circuit")

    def test_mixcolumns_inverse(self):
        inv = CIRCUITS / "aes-invmixcolumns" / "aes-invmixcolumns.mat.txt"
        self.copy(inv)
        ok = self.copy(CIRCUITS / "aes-mixcolumns" / "aes-mixcolumns.mat.txt")
        self.assertPasses(ok)

        def edit(t):
            lines = t.splitlines()
            k = next(i for i, l in enumerate(lines) if set(l.split()) <= {"0", "1"} and len(l.split()) > 2)
            w = lines[k].split()
            w[-1] = "1" if w[-1] == "0" else "0"
            lines[k] = " ".join(w)
            return "\n".join(lines) + "\n"
        bad = self.copy(CIRCUITS / "aes-mixcolumns" / "aes-mixcolumns.mat.txt", edit=edit)
        self.assertFails(bad, says="is not the inverse")

    def test_map_without_reference_is_reported(self):
        d = self.tmp / "no-such-map"
        d.mkdir()
        shutil.copy(JOLTIK / "joltik.mat.txt", d / "no-such-map.mat.txt")
        rc, out = run(d / "no-such-map.mat.txt")
        self.assertEqual(rc, 0, out)
        self.assertIn("no NIST circuit to compare", out)


if __name__ == "__main__":
    unittest.main()
