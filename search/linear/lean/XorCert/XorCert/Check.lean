import XorCert.Spec

/-!
# The checker

An executable, kernel-reducible checker.  It propagates one bit mask per signal: bit `j < n`
of a signal's mask says whether input `j` is in the XOR, and bit `n` is the constant (set by an
odd number of XNOR gates on the way; always 0 in an XOR circuit).  Input `j` has mask `2^j`; a
gate's mask is the XOR of its operands' masks (`Nat.xor` on literals is GMP-accelerated in the
kernel), XOR `2^n` for an XNOR gate.  Each signal also carries its depth.  The checker rejects a
gate that reads a signal not yet defined and compares every output's mask with its matrix row
(and constant).

Written for fast kernel reduction: plain structural recursion, `Bool` tests with `Nat.blt` /
`Nat.beq` (kernel-accelerated on literals), and the signal table kept as a list with the newest
signal first, so adding a signal is one `cons`.  `XorCert.Sound` proves
`check_sound : check c m G D = true → Certified c m G D`.
-/

namespace XorCert

/-- Element `i` of `l` counting from the head; `(0, 0)` when out of range. -/
def getR : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => (0, 0)
  | p :: _, 0 => p
  | _ :: l, i + 1 => getR l i

/-- Membership in a list of naturals, as a `Bool`. -/
def memB (k : Nat) : List Nat → Bool
  | [] => false
  | a :: l => Nat.beq a k || memB k l

/-- (mask, depth) of a gate from the (mask, depth) of its operands; `pow = 2^n` is the constant
bit, flipped for an XNOR gate (`neg`). -/
def combine (pow : Nat) (neg : Bool) (p q : Nat × Nat) : Nat × Nat :=
  (p.1 ^^^ q.1 ^^^ (bif neg then pow else 0), Nat.max p.2 q.2 + 1)

/-- The input signals' (mask, depth), newest (input `k-1`) first. -/
def inputTable : Nat → List (Nat × Nat)
  | 0 => []
  | k + 1 => (2 ^ k, 0) :: inputTable k

/-- Run gates `k, k+1, ...` on the table `acc` of `len` signals (newest first). `none` if a gate
reads a signal that is not defined yet. -/
def run (pow : Nat) (xn : List Nat) :
    List (Nat × Nat) → List (Nat × Nat) → Nat → Nat → Option (List (Nat × Nat))
  | [], acc, _, _ => some acc
  | g :: gs, acc, len, k =>
    bif Nat.blt g.1 len && Nat.blt g.2 len then
      run pow xn gs
        (combine pow (memB k xn) (getR acc (len - 1 - g.1)) (getR acc (len - 1 - g.2)) :: acc)
        (len + 1) (k + 1)
    else none

/-- Check one output against its row `r` and constant `c`; `d` is the largest depth of the
outputs after it.  Returns the updated largest depth. -/
def outOne (pow : Nat) (acc : List (Nat × Nat)) (total : Nat) :
    Option Nat → Nat → Bool → Nat → Option Nat
  | none, r, c, d => bif Nat.beq r 0 && !c then some d else none
  | some i, r, c, d =>
    bif Nat.blt i total && Nat.blt r pow &&
        Nat.beq (getR acc (total - 1 - i)).1 (r ^^^ (bif c then pow else 0)) then
      some (Nat.max (getR acc (total - 1 - i)).2 d)
    else none

/-- Check all outputs against the rows and constants (as many outputs as rows); returns the
largest output depth. -/
def outs (pow : Nat) (acc : List (Nat × Nat)) (total : Nat) :
    List (Option Nat) → List Nat → List Bool → Option Nat
  | [], [], _ => some 0
  | o :: os, r :: rs, cs =>
    match outs pow acc total os rs cs.tail with
    | none => none
    | some d => outOne pow acc total o r (cs.headD false) d
  | _, _, _ => none

/-- The certificate checker: does `c` compute `m` with exactly `G` gates and depth exactly `D`? -/
def check (c : Circuit) (m : Matrix) (G D : Nat) : Bool :=
  Nat.beq c.n m.n && Nat.beq c.gates.length G &&
    match run (2 ^ c.n) c.xnor c.gates (inputTable c.n) c.n 0 with
    | none => false
    | some acc =>
      match outs (2 ^ c.n) acc (c.n + c.gates.length) c.outputs m.rows m.consts with
      | none => false
      | some d => Nat.beq d D

end XorCert
