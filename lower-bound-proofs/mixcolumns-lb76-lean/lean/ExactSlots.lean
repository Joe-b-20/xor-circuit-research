import SixWitness
import SixRequired
import FourBound

/-!
A short certificate is checked here against the actual block semantics.
Each selected linear combination cancels all but one non-input variable.
-/
namespace MC.ExactSlots
open MC.Sharing MC.Short MC.Slots
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
abbrev Vars := List Mask
abbrev Clause := Vars × Vars × Vars

def value (L : Vars) : Mask := L.foldr (· ^^^ ·) 0
def read (f : Test) (L : Vars) := L.foldr (fun x s => f x ^^ s) false
def valid (B S : Vars) : Vars → Bool
  | [] => true
  | [x] => S.contains x
  | [x,y] => B.contains x && B.contains y
  | _ => false
def check (B S : Vars) (c : Clause) :=
  valid B S c.1 && valid B S c.2.1 && valid B S c.2.2 &&
    (value c.1 ^^^ value c.2.1 == value c.2.2)
def vars (c : Clause) := (c.1 ++ c.2.1 ++ c.2.2).filter (fun x => !inputs.contains x)

variable {B S : Vars} {f : Test}
theorem blockOk {L : Vars} (h : valid B S L) : Block B S f (value L) (read f L) := by
  match L with
  | [] => exact .empty
  | [x] =>
    simp [value,read]
    exact .slot (List.contains_iff_mem.mp h)
  | [x,y] =>
    simp [valid] at h
    simp [value,read]
    exact .pair h.1 h.2
  | _::_::_::_ => simp [valid] at h

theorem concat (A D : Vars) : read f (A++D) = (read f A ^^ read f D) := by
  induction A with
  | nil => simp [read]
  | cons x A ih =>
    simp only [List.cons_append,read,List.foldr_cons] at *
    rw [ih,Bool.xor_assoc]

theorem skipInputs (A : Vars) (z : Zero f inputs) :
    read f (A.filter (fun x => !inputs.contains x)) = read f A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    by_cases m : x ∈ inputs
    · simp [m,read,z x m] at *
      exact ih
    simp [m,read] at *
    exact ih

theorem rowOk {c : Clause} (p : check B S c) (a : Agrees B S f) (z : Zero f inputs) :
    read f (vars c) = false := by
  simp only [check,Bool.and_eq_true,beq_iff_eq] at p
  obtain ⟨⟨⟨i,j⟩,k⟩,e⟩ := p
  rw [vars,skipInputs _ z,concat,concat,a (blockOk i) (blockOk j) (blockOk k) e,Bool.xor_self]

def toggle (x : Mask) : Vars → Vars
  | [] => [x]
  | y::L => if x = y then L else y::toggle x L

theorem toggleOk (x : Mask) (L : Vars) : read f (toggle x L) = (f x ^^ read f L) := by
  induction L with
  | nil => rfl
  | cons y L ih =>
    rw [toggle]
    split
    · subst y;simp [read]
    simp only [read,List.foldr_cons] at *
    rw [ih,Bool.xor_left_comm]

def combine (A D : Vars) := A.foldr toggle D

theorem combineOk (A D : Vars) : read f (combine A D) = (read f A ^^ read f D) := by
  induction A with
  | nil => simp [read,combine]
  | cons x A ih =>
    change read f (toggle x (combine A D)) = ((f x ^^ read f A) ^^ read f D)
    rw [toggleOk,ih,Bool.xor_assoc]

def total (cs : List Clause) := cs.foldr (fun c L => combine (vars c) L) []
theorem totalOk {cs : List Clause} (p : ∀ c ∈ cs, check B S c)
    (a : Agrees B S f) (z : Zero f inputs) : read f (total cs) = false := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change read f (combine (vars c) (total cs)) = false
    rw [combineOk,rowOk (p c List.mem_cons_self) a z,
      ih (fun v h => p v (List.mem_cons_of_mem _ h)),Bool.false_xor]

def selected (cs : List Clause) (k : Selector) :=
  cs.zipIdx.filterMap (fun p => if k.getLsbD p.2 then some p.1 else none)

theorem selected_sub (cs : List Clause) (k : Selector) : selected cs k ⊆ cs := by
  intro c h
  obtain ⟨⟨v,i⟩,m,q⟩ := List.mem_filterMap.mp h
  split at q
  · have e : v = c := Option.some.inj q
    subst c
    have g : v ∈ cs.zipIdx.map Prod.fst := List.mem_map.mpr ⟨_,m,rfl⟩
    simpa using g
  contradiction

def ok (B S : Vars) (cs : List Clause) (ks : List Selector) :=
  let targets := ks.map fun k => total (selected cs k)
  cs.all (check B S) && (B++S).all fun x => inputs.contains x || targets.contains [x]

theorem sound {cs : List Clause} {ks : List Selector} (h : ok B S cs ks) : Determines B S := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,
      List.mem_map] at h
  intro f a z x hx
  rcases h.2 x hx with inp | ⟨k,_,eq⟩
  · exact z _ inp
  have r := totalOk (cs:=selected cs k) (fun c m => h.1 _ (selected_sub cs k m)) a z
  rw [eq] at r
  simpa [read] using r

/-- Decode proposed equations. The checker tests every resulting clause and
its use directly, so soundness does not depend on a faithful decoder. -/
def paired : Vars → List Vars
  | x::y::L => [x,y]::paired L
  | _ => []

def decode (B S : Vars) (r : Row) : Clause :=
  let on (L : Vars) (i : Nat) := (L.zipIdx i).filterMap
    (fun p => if r.getLsbD p.2 then some p.1 else none)
  let cs := paired (on B 0) ++ (on S 64).map (fun v => [v])
  (cs[0]?.getD [],cs[1]?.getD [],cs[2]?.getD [])

theorem forward : ShortSystem false forwardValues := by
  refine ⟨?_,sound (cs:=forwardRows.map (decode (core false) forwardValues))
    (ks:=forwardProofs) (by native_decide)⟩
  have h : forwardValues.all (fun v => !oddMask v) = true := by native_decide
  simpa [List.all_eq_true] using h

theorem transpose : ShortSystem true transposeValues := by
  refine ⟨?_,sound (cs:=transposeRows.map (decode (core true) transposeValues))
    (ks:=transposeProofs) (by native_decide)⟩
  have h : transposeValues.all (fun v => !oddMask v) = true := by native_decide
  simpa [List.all_eq_true] using h

theorem transposeExact :
    (∀ S, ShortSystem true S → 6 ≤ S.length) ∧
    (∃ S, ShortSystem true S ∧ S.length = 6) :=
  ⟨fun _ h => Distance.six h,_,transpose,rfl⟩

theorem forwardInterval :
    (∀ S, ShortSystem false S → 5 ≤ S.length) ∧
    (∃ S, ShortSystem false S ∧ S.length = 6) :=
  ⟨fun _ h => PairRank.five h,_,forward,rfl⟩

#print axioms MC.ExactSlots.transposeExact
#print axioms MC.ExactSlots.forwardInterval
end MC.ExactSlots
