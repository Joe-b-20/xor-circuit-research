import BoundaryUse
import Shapes
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
variable {gs : List Gate} {t : Bool} {L : Word}

def visits (B L : Word) := (L.map fun x => (B.count x : Int)).sum
def degreeAt (gs : List Gate) (x : Mask) := (gs.flatMap eqn).count x
def spill (gs : List Gate) (x : Mask) := degreeAt gs x - 2
def overflowAt (t : Bool) (gs : List Gate) := ((core t).map (spill gs)).sum

theorem visAdd (B C L : Word) : visits (B ++ C) L = visits B L + visits C L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [visits,List.map_cons,List.sum_cons,List.count_append,Int.natCast_add] at ih ⊢
    omega

theorem visOne (x : Mask) (L : Word) : visits [x] L = (L.count x : Int) := by
  induction L with
  | nil => simp [visits]
  | cons y L ih =>
    by_cases eq : y = x
    · subst y;simp [visits,List.count_cons] at *;omega
    simp [visits,List.count_cons,eq,Ne.symm eq] at ih ⊢
    exact ih

theorem asFlag (nd : L.Nodup) (s : L ⊆ core t) (x : Mask) :
    visits [x] L = flag t L.contains x := by
  rw [visOne,nd.count]
  by_cases h : x ∈ L
  · simp [flag,counted,h,(kindB _ _).mpr (s h)]
  simp [flag,counted,h]

theorem visitBank (nd : L.Nodup) (s : L ⊆ core t) (B : Board) :
    fBank t L.contains B = visits (primary B) L := by
  induction B with
  | nil =>
    clear s nd
    change (0 : Int) = visits [] L
    induction L with
    | nil => rfl
    | cons x xs ih =>
      change (0 : Int) = 0 + visits [] xs
      omega
  | cons w B ih =>
    change flag t L.contains w.1 + fBank t L.contains B = visits ([w.1] ++ primary B) L
    rw [visAdd,ih,asFlag nd s]

theorem visitPress (nd : L.Nodup) (s : L ⊆ core t) (G : List Gate) :
    press t L.contains G = visits (G.flatMap eqn) L - 3*visits (G.map val) L := by
  induction G with
  | nil =>
    have a : visits [] L = 0 := by
      clear s nd
      induction L <;> simp_all [visits]
    rw [List.flatMap_nil,List.map_nil,a];rfl
  | cons g G ih =>
    rw [press_cons,ih,List.flatMap_cons,List.map_cons]
    change excess t L.contains g + _ =
      visits (([g.1] ++ [g.2] ++ [val g]) ++ G.flatMap eqn) L - 3*visits ([val g] ++ G.map val) L
    rw [visAdd,visAdd,visAdd,visAdd,asFlag nd s,asFlag nd s,asFlag nd s]
    unfold excess
    omega

theorem visitsCover {B : Word} (n : B.Nodup) (s : L ⊆ B) : visits B L = (L.length : Int) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨i,j⟩ := List.cons_subset.mp s
    specialize ih j
    simp only [visits,List.map_cons,List.sum_cons,n.count,if_pos i,List.length_cons] at ih ⊢
    omega

/-- Count each occurrence in the two parents and the result of every gate. -/
theorem subsetPressure (ok : Run t gs) (fr : Fresh gs) (nd : L.Nodup) (s : L ⊆ core t) :
    pressure t L.contains gs = visits (gs.flatMap eqn) L - 2*(L.length : Int) := by
  have n := (endpoints t).2.2.2.2.2.2.1
  have nw : (wires gs).Nodup := by
    clear ok
    induction gs with
    | nil => exact (List.nodup_append.mp n).1
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fr.1,ih fr.2⟩
  have a := visitsCover n s
  change visits (inputs ++ rows t) L = _ at a
  have b := visitsCover nw (List.Subset.trans s ok.2)
  rw [visAdd] at a
  rw [wires,visAdd] at b
  rw [pressure,visitPress nd s,visitBank nd s,visitBank nd s,(endpoints t).1,(endpoints t).2.2.1]
  omega

def busy (gs : List Gate) (Q : Word) := Q.filter fun x => decide (2 < degreeAt gs x)

theorem busySum (gs : List Gate) (Q : Word) :
    visits (gs.flatMap eqn) (busy gs Q) - 2*((busy gs Q).length : Int) =
      ((Q.map (spill gs)).sum : Int) ∧ (busy gs Q).length ≤ (Q.map (spill gs)).sum := by
  induction Q with
  | nil => simp [busy,visits]
  | cons x Q ih =>
    simp only [busy,List.filter_cons,decide_eq_true_eq,List.map_cons,List.sum_cons,
      Int.natCast_add,spill,degreeAt,visits] at ih ⊢
    split <;> (try simp only [List.map_cons,List.sum_cons,List.length_cons]) <;> omega

theorem pressureReading (ok : Run t gs) (fr : Fresh gs) :
    pressure t (busy gs (core t)).contains gs = (overflowAt t gs : Int) ∧
      (busy gs (core t)).length ≤ overflowAt t gs := by
  have d : (busy gs (core t)).Nodup := (endpoints t).2.2.2.2.2.2.1.filter _
  rw [subsetPressure ok fr d (fun _ i => (List.mem_filter.mp i).1)]
  exact busySum gs (core t)

#print axioms MC.Reverse.pressureReading
end MC.Reverse
