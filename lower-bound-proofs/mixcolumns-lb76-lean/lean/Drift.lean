import Std

/-! Arithmetic part of the steady transpose argument.
These lemmas use explicit incidence hypotheses. Constructing canonical
transposes of a gate list and deriving these hypotheses are outside this
module. This file does not assert a circuit lower bound. -/

namespace MC.Drift

structure Uses where
  d : Nat  -- operand uses including a terminal use
  k : Nat  -- uses with odd contribution

def cost (v : Uses) : Nat := v.d - (v.k+1)/2 - 1
def half (v : Uses) : Nat := (v.k+1)/2
def pressure (v : Uses) : Nat := v.d - 2
def surplus (v : Uses) : Nat := (v.k-1)/2
def total (f : Uses → Nat) (vs : List Uses) := (vs.map f).sum

/-- On an input, k is odd. On an output the terminal ensures k is
positive. In both cases half the excess weighted degree is (k-1)/2. -/
theorem boundary (bs : List Uses) (ok : ∀ v ∈ bs, 1 ≤ v.k ∧ v.k ≤ v.d) :
    total cost bs + total surplus bs = total pressure bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hp,hle⟩ := ok b List.mem_cons_self
    have h := ih (fun v m => ok v (List.mem_cons_of_mem _ m))
    simp only [total,List.map_cons,List.sum_cons] at h ⊢
    unfold cost surplus pressure
    unfold cost surplus pressure at h
    omega

theorem helpers (hs : List Uses) (ok : ∀ v ∈ hs, 2 ≤ v.d ∧ v.k ≤ v.d) :
    total cost hs + total half hs + hs.length = total Uses.d hs := by
  induction hs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨hp,hle⟩ := ok b List.mem_cons_self
    have h := ih (fun v m => ok v (List.mem_cons_of_mem _ m))
    simp only [total,List.map_cons,List.sum_cons,List.length_cons] at h ⊢
    unfold cost half
    unfold cost half at h
    omega

/-- G is the gate count, x and y count odd-odd and even-even gates,
s counts missing labels plus helper-helper edges. Primed quantities are
for the next phase. The hypotheses state the four counting identities
used from the circuit argument. -/
theorem exact_step (bs hs : List Uses) (G x y s e x' e' : Nat)
    (ob : ∀ v ∈ bs, 1 ≤ v.k ∧ v.k ≤ v.d)
    (oh : ∀ v ∈ hs, 2 ≤ v.d ∧ v.k ≤ v.d)
    (gates : G = 32 + hs.length + x + y)
    (degree : total Uses.d hs + y = 32 + s)
    (weight : 2*x' = 32 + e + total half hs + total surplus bs)
    (origins : e' = total cost hs + total cost bs) :
    e' + G + 2*x' = e + 96 + x + s + total pressure bs := by
  have := boundary bs ob
  have := helpers hs oh
  omega

/-- Adding the two steps retains the exact pressure cost when e is
restored by double transposition. -/
theorem two_steps (G x x' e e' s s' P P' : Nat)
    (a : e' + G + 2*x' = e + 96 + x + s + P)
    (b : e + G + 2*x = e' + 96 + x' + s' + P') :
    192 + s + s' + P + P' = 2*G + x + x' := by omega

#print axioms MC.Drift.exact_step
#print axioms MC.Drift.two_steps
end MC.Drift
