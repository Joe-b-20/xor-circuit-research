import PeakRates
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Dense
set_option maxHeartbeats 6200000
set_option maxRecDepth 7200

/-- All pair counts are ordered. -/
def demand (q l a j t : Nat) : Nat :=
  if l ≠ q then 0 else
  if j = 0 then 18 else
  if 2 ≤ t then 0 else
  if 2 ≤ j then (if t = 0 then 4 else 0) else
  if t = 0 then 12 else if 4 ≤ a then 8 else 6

def capRow (q l a j t : Nat) (b : Int) : Row :=
  ⟨54-2*b,22-q-b,(22+b)/3,min (3*(l:Int)) (2*(l:Int)+a),a,Five.limit q,
    pairCost q - (max (Lane.lostPairs a) (demand q l a j t) : Nat),j,pairCost l,t⟩

def screen (q l a j t : Nat) (b : Int) :=
  decide (6 ≤ b+q ∧ b+q+j ≤ 22 ∧ 3+((q-l:Nat):Int) ≤ b+((j*(q-l):Nat):Int) ∧
    (0 < t → 0 < j)) && test q l (capRow q l a j t b)

def clearAt (q : Nat) :=
  (List.range (q+1)).all fun l => (List.range 7).all fun a =>
    (List.range (23-q)).all fun b => (List.range (23-q-b)).all fun j =>
      (List.range 3).all fun t => !screen q l a j t b

theorem finite : (List.range 10).all clearAt = true := by native_decide

theorem empty {q l a j t : Nat} {b : Int} (low : q ≤ 9) (ll : l ≤ q) (aa : a ≤ 6)
    (tt : t ≤ 2) (bb : 0 ≤ b) (p : screen q l a j t b = true) : False := by
  have s := of_decide_eq_true (Bool.and_eq_true_iff.mp p).1
  have x := List.all_eq_true.mp finite q (List.mem_range.mpr (by omega))
  have u := List.all_eq_true.mp x l (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp u a (List.mem_range.mpr (by omega))
  have w := List.all_eq_true.mp v b.toNat (List.mem_range.mpr (by omega))
  have y := List.all_eq_true.mp w j (List.mem_range.mpr (by omega))
  have z := List.all_eq_true.mp y t (List.mem_range.mpr (by omega))
  rw [Int.toNat_of_nonneg bb,p] at z
  contradiction

noncomputable section
open Classical
variable {gs : List Gate} {H : Word}
def shortage (gs : List Gate) := min 2 (stat true gs thin).toNat

theorem thinFacts (gs : List Gate) (H : Word) :
    0 ≤ total true gs H thin ∧ total true gs H thin ≤ 2*total true gs H emptyRow ∧
    ∀ x ∈ H, thin (rCount true gs x) (uCount true gs x) ≤ total true gs H thin := by
  induction H with
  | nil => simp [total]
  | cons x H ih =>
    rw [total_cons,total_cons]
    obtain ⟨a,b,c⟩ := ih
    have l : 0 ≤ thin (rCount true gs x) (uCount true gs x) ∧
        thin (rCount true gs x) (uCount true gs x) ≤ 2*emptyRow (rCount true gs x) (uCount true gs x) := by
      unfold thin emptyRow;split <;> omega
    refine ⟨by omega,by omega,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|u
    · omega
    have := c y u
    omega

structure Case (gs : List Gate) : Prop where
  ok : Run true gs
  fr : Fresh gs
  len : gs.length = 76
  hi : score true gs ≤ 9
  eq : X gs = score true gs + 22

def gaps (gs : List Gate) := holes true gs (absent true gs)
def sat (gs : List Gate) := (Lane.loaded true gs).length

theorem limit (c : Case gs) : (gaps gs).length <
    demand (absent true gs).length (close gs).length (sat gs) (shadow gs).length (shortage gs) := by
  apply Nat.lt_of_not_ge
  intro m
  have ok := c.ok
  have fr := c.fr
  have n := c.len
  have s := c.hi
  have x := c.eq
  have a := labelCounts ok.1 fr true
  have y := (Y_range gs).1
  have h := helpCount ok fr
  have z : 0 ≤ HH true gs := by unfold HH;omega
  have b : 6 ≤ score true gs := scoreBound ok fr
  have l := partition gs
  have j : (shadow gs).length ≤ (helpers true gs).length := List.length_filter_le _ _
  have d := strongCut ok fr
  rw [← Int.natCast_mul,show (far gs).length = (absent true gs).length - (close gs).length by omega] at d
  have lo : (absent true gs).length ≤ 9 := by omega
  have w : 0 ≤ stat true gs thin ∧ stat true gs thin ≤ 2*((shadow gs).length:Int) := by
    rw [← shadowCount]
    exact ⟨(thinFacts gs _).1,(thinFacts gs _).2.1⟩
  have t : shortage gs ≤ 2 ∧ ((shortage gs:Int) ≤ stat true gs thin) ∧
      (0 < shortage gs → 0 < (shadow gs).length) := by unfold shortage;omega
  apply empty (q:=(absent true gs).length) (l:=(close gs).length) (a:=sat gs) (j:=(shadow gs).length)
    (t:=shortage gs) (b:=Y gs+HH true gs) lo (by omega) (saturationCap ok.1 fr true) t.1 (by omega)
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩
  have v := minimumContacts ok fr
  have f := fullBudget ok.1 fr true
  have L := Lane.laneEngaged ok.1 fr true
  have A : (engaged true gs (absent true gs)).length ≤ (close gs).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(List.mem_filter.mp i).1,decide_eq_true (four i)⟩
  have O := PrivateHelper.available ok.1 fr true
  have P := Five.packing ok.1 fr true
  have E := Lane.pathBudget ok.1 fr true
  have R := holeCount ok.1 fr true
  have U : (packOn true gs (helpers true gs) (close gs)).length ≤ (close gs).length * ((close gs).length-1) :=
    packOnSize ok.1 fr ((ndOdd fr).filter _) (List.Subset.refl _) (((evenND fr).filter _).filter _)
  have J := shadowCount gs
  refine relax _ _ (summed ok.1 fr lo (H:=helpers true gs) (List.Subset.refl _))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    simp only [account,capRow,stat,sat,Lane.loaded,gaps,pairCost] at *
    omega

theorem short (c : Case gs) : (close gs).length = (absent true gs).length := by
  have h := limit c
  unfold demand at h
  split at h <;> omega

theorem even (c : Case gs) {x : Mask} (i : x ∈ wires gs) (o : oddMask x = false) : Near x 4 := by
  by_cases a : x ∈ listed true gs
  · exact (pair a).le (by decide)
  apply Classical.byContradiction
  intro n
  have j : x ∈ far gs := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨evenMem true i o,
    by simp [a]⟩,by simp [n]⟩
  have := partition gs
  have := short c
  have := List.length_pos_of_mem j
  omega
end
#print axioms MC.Peak.limit
end MC.Peak
