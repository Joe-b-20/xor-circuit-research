/-!
# Specification: XOR circuits and GF(2) linear maps

Everything a reader must trust about the *meaning* of a certificate is in this file (about
70 lines of definitions).  Nothing here is evaluated when a certificate is checked: the kernel
evaluates the checker (`XorCert.Check`), and `XorCert.Sound` proves that an accepting run of the
checker implies the statements defined here.

* A circuit over `n` inputs is a straight-line program of two-input XOR gates.  Signals
  `0 .. n-1` are the inputs; gate `k` (0-based) defines signal `n + k` as the XOR of the two
  signals it names.  Each output is a signal index, or `none` for a constant-zero output.
  For affine maps (one map in the collection, `aes-sbox-bottom`) a gate may be an XNOR (the
  negated XOR): `xnor` lists the indices `k` of those gates; it is empty (the default) for a
  pure XOR circuit.
* A matrix over `n` inputs is a list of rows; a row is a bit mask: bit `j` of the row is the
  coefficient of input `j`.  Output `r` of the map is the XOR (sum in GF(2)) of the inputs
  selected by row `r`, XORed with the constant `consts[r]` (`false` when `consts` is shorter;
  `consts` is empty, the default, for a linear map).
* Depth: inputs have depth 0, a gate has depth `1 + max` of its operands' depths; the depth of
  a circuit is the largest depth of an output (a constant-zero output has depth 0).
-/

namespace XorCert

/-- A two-input XOR (and XNOR) straight-line program over `n` inputs. -/
structure Circuit where
  /-- number of inputs (signals `0 .. n-1`) -/
  n : Nat
  /-- gate `k` computes signal `n + k` = signal `a` XOR signal `b` -/
  gates : List (Nat × Nat)
  /-- output `r` is a signal index, or `none` for the constant 0 -/
  outputs : List (Option Nat)
  /-- indices `k` of the gates that are XNOR instead of XOR (empty for an XOR circuit) -/
  xnor : List Nat := []
  deriving Repr, DecidableEq

/-- A GF(2) matrix with `n` columns; row `r` as a bit mask (bit `j` = coefficient of input `j`),
and optional output constants (an affine map; empty for a linear map). -/
structure Matrix where
  n : Nat
  rows : List Nat
  consts : List Bool := []
  deriving Repr, DecidableEq

/-- `dot row k x` = XOR over `j < k` of (bit `j` of `row` AND `x j`): the GF(2) inner product of
the first `k` bits of `row` with the input assignment `x`. -/
def dot (row : Nat) : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, x => dot row k x ^^ (row.testBit k && x k)

/-- Row-by-row values of the map: row `r` gives `dot row n x` XOR its constant (the head of
`cs`, `false` once `cs` is exhausted). -/
def applyRows (n : Nat) (x : Nat → Bool) : List Nat → List Bool → List Bool
  | [], _ => []
  | r :: rs, cs => (dot r n x ^^ cs.headD false) :: applyRows n x rs cs.tail

/-- The map of a matrix applied to the input assignment `x`: one Bool per row. -/
def Matrix.apply (m : Matrix) (x : Nat → Bool) : List Bool :=
  applyRows m.n x m.rows m.consts

/-- Value of gate `k` with operands `g`, given the values `vs` of all earlier signals. -/
def gateValue (xnor : List Nat) (k : Nat) (vs : List Bool) (g : Nat × Nat) : Bool :=
  (vs.getD g.1 false ^^ vs.getD g.2 false) ^^ decide (k ∈ xnor)

/-- Execute gates `k, k+1, ...`, appending each gate's value to the signal values `vs`. -/
def runGates (xnor : List Nat) : Nat → List (Nat × Nat) → List Bool → List Bool
  | _, [], vs => vs
  | k, g :: gs, vs => runGates xnor (k + 1) gs (vs ++ [gateValue xnor k vs g])

/-- Values of all signals (inputs first, then one per gate, in order) on input assignment `x`. -/
def Circuit.signals (c : Circuit) (x : Nat → Bool) : List Bool :=
  runGates c.xnor 0 c.gates ((List.range c.n).map x)

/-- Value of one output. -/
def Circuit.outValue (c : Circuit) (x : Nat → Bool) : Option Nat → Bool
  | some i => (c.signals x).getD i false
  | none => false

/-- Values of the outputs on input assignment `x`. -/
def Circuit.eval (c : Circuit) (x : Nat → Bool) : List Bool :=
  c.outputs.map (c.outValue x)

/-- Every gate reads only inputs and earlier gates; every output names an existing signal. -/
def WellFormed (c : Circuit) : Prop :=
  (∀ k (h : k < c.gates.length), c.gates[k].1 < c.n + k ∧ c.gates[k].2 < c.n + k) ∧
  (∀ o ∈ c.outputs, ∀ i, o = some i → i < c.n + c.gates.length)

/-- **The correctness statement.**  `c` is a well-formed circuit with as many inputs as `m` has
columns, and for every input assignment `x` its outputs are exactly the rows of `m` applied to `x`
(same number of outputs as rows, output `r` = `dot (row r) x` XOR constant `r`). -/
def Computes (c : Circuit) (m : Matrix) : Prop :=
  c.n = m.n ∧ WellFormed c ∧ ∀ x : Nat → Bool, c.eval x = m.apply x

/-- One step of the depth computation. -/
def depthStep (ds : List Nat) (g : Nat × Nat) : List Nat :=
  ds ++ [max (ds.getD g.1 0) (ds.getD g.2 0) + 1]

/-- Depth of every signal: inputs 0, a gate 1 + the larger depth of its operands. -/
def Circuit.depths (c : Circuit) : List Nat :=
  c.gates.foldl depthStep (List.replicate c.n 0)

/-- Depth of one output (a constant-zero output has depth 0). -/
def Circuit.outDepth (c : Circuit) : Option Nat → Nat
  | some i => c.depths.getD i 0
  | none => 0

/-- Depth of the circuit: the largest output depth (0 if there are no outputs). -/
def Circuit.depth (c : Circuit) : Nat :=
  (c.outputs.map c.outDepth).foldr max 0

/-- Number of gates. -/
def Circuit.gateCount (c : Circuit) : Nat := c.gates.length

/-- **The G@D claim**: `c` computes `m`, has exactly `G` gates, and its depth is exactly `D`. -/
def Certified (c : Circuit) (m : Matrix) (G D : Nat) : Prop :=
  Computes c m ∧ c.gateCount = G ∧ c.depth = D

end XorCert
