import SingleUse
import Complement
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 5000000

variable {F T gs : List Gate} {e a : Int}

def spike (F T : List Gate) (p : Mask × Mask) :=
  (degreeAt F p.1 = 1 ∧ degreeAt T p.2 = 3) ∨
  (degreeAt F p.1 = 3 ∧ degreeAt T p.2 = 1)

def singles (t : Bool) (gs : List Gate) := (core t).filter fun x => degreeAt gs x == 1

theorem exactOne (h : Stable F T e a) {p : Mask × Mask} (m : p ∈ boundaryPairs) :
    (degreeAt F p.1 = 1 ∧ 2 ≤ degreeAt T p.2) ∨
    (degreeAt T p.2 = 1 ∧ 2 ≤ degreeAt F p.1) := by
  have := pairing h m
  have := oneSide h m
  omega

theorem counts (h : Stable F T e a) :
    (singles false F).length + (singles true T).length = 64 ∧
    overflowAt false F + overflowAt true T = (boundaryPairs.map (lost F T)).sum := by
  have add (L R : List Nat) : (L ++ R).sum = L.sum + R.sum := by
    induction L with
    | nil => simp
    | cons x L ih => simp [ih,Nat.add_assoc]
  let c := fun gs (L : Word) => (L.filter fun x => degreeAt gs x == 1).length
  let u := fun gs (L : Word) => (L.map (spill gs)).sum
  have aux (B : Board) (s : B ⊆ boundaryPairs) :
      c F (primary B) + c T (side B) = B.length ∧
      u F (primary B) + u T (side B) = (B.map (lost F T)).sum := by
    induction B with
    | nil => simp [c,u,primary,side]
    | cons p B ih =>
      obtain ⟨m,b⟩ := List.cons_subset.mp s
      specialize ih b
      have q := exactOne h m
      have e : spill F p.1 + spill T p.2 = lost F T p := by
        unfold spill lost jointDegree;omega
      simp only [c,u,primary,side,List.map_cons,List.sum_cons,List.filter_cons,
        beq_iff_eq,List.length_cons] at ih ⊢
      split <;> split <;> (try simp only [List.length_cons]) <;> omega
  have q := aux boundaryPairs (List.Subset.refl _)
  rw [data.1,data.2.1,data.2.2.1] at q
  change c F (core false) + c T (inputs ++ rows true) = 64 ∧
    u F (core false) + u T (inputs ++ rows true) = _
  simp only [c,u,List.filter_append,List.length_append,List.map_append,add] at q ⊢
  omega

theorem pressureEquality (h : Stable F T e a) :
    ((overflowAt false F : Int) + overflowAt true T) =
      2*(F.length : Int) + X F - score false F + X T - score true T - 192 := by
  rw [← Int.natCast_add,(counts h).2,balance h]

theorem singlesBill {t : Bool} (ok : Run t gs) (fr : Fresh gs) (pos : ∀ x ∈ core t, 0 < degreeAt gs x) :
    ((singles t gs).length : Int) = 128 + overflowAt t gs - ((gs.length : Int) + X gs - score t gs) := by
  have aux (B : Word) (s : B ⊆ core t) :
      (((B.filter fun x => degreeAt gs x == 1).length) : Int) =
        2*(B.length : Int) + (B.map (spill gs)).sum - visits (gs.flatMap eqn) B := by
    induction B with
    | nil => rfl
    | cons p B ih =>
      obtain ⟨m,b⟩ := List.cons_subset.mp s
      specialize ih b
      have q := pos p m
      have z : (gs.flatMap eqn).count p = degreeAt gs p := rfl
      have v : spill gs p = degreeAt gs p - 2 := rfl
      simp only [List.filter_cons,List.map_cons,List.sum_cons,beq_iff_eq,List.length_cons,visits] at ih ⊢
      split <;> (try simp only [List.length_cons]) <;> omega
  have r := aux (core t) (List.Subset.refl _)
  have len : (core t).length = 64 := by cases t <;> rfl
  rw [len,volume ok fr] at r
  exact r

theorem splitCount (h : Stable F T e a) (n : F.length = 75) :
    ((singles false F).length = 32 ∧ (singles true T).length = 32) ∨
    ((singles false F).length = 33 ∧ (singles true T).length = 31) := by
  have s := (counts h).1
  have b := singlesBill h.forward (freshLeast h.forward h.minimum) (by
    intro x m
    rw [← data.1] at m
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    exact (pairing h i).1)
  have k := List.all_eq_true.mp PrivateHelper.count.2.2.2 _ (PrivateHelper.necessary h n)
  have r := paid h n
  simp only [PrivateHelper.pattern,shape,slack,decide_eq_true_eq] at k r
  omega

def Matched (F T : List Gate) :=
  (shape F T ∈ PrivateHelper.tier 0 ∧ ∀ p ∈ boundaryPairs, ordinary F T p) ∨
  (shape F T ∈ PrivateHelper.tier 1 ∧ ∃ p ∈ boundaryPairs, spike F T p ∧
    ∀ q ∈ boundaryPairs, q ≠ p → ordinary F T q)

theorem classification (h : Stable F T e a) (n : F.length = 75) : Matched F T := by
  have m := PrivateHelper.necessary h n
  rcases complementary h n with ⟨s,k⟩ | ⟨s,p,i,v,q⟩
  · exact .inl ⟨List.mem_filter.mpr ⟨m,decide_eq_true s⟩,k⟩
  refine .inr ⟨List.mem_filter.mpr ⟨m,decide_eq_true s⟩,p,i,?_,q⟩
  have := oneSide h i
  unfold spike
  unfold exceptional at v
  omega

/-- A putative size-75 circuit forces a shortest pair with a completely
specified list of allowed occurrence patterns, up to the exceptional pair. -/
theorem frontier75 (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ PrivateHelper.reduced ∧
      Matched F T ∧
      ((overflowAt false F : Int) + overflowAt true T = slack (shape F T)) ∧
      (((singles false F).length = 32 ∧ (singles true T).length = 32) ∨
       ((singles false F).length = 33 ∧ (singles true T).length = 31)) := by
  obtain ⟨F,T,e,a,h,l,m,_⟩ := PrivateHelper.frontier hc n
  refine ⟨F,T,e,a,h,l,m,classification h l,?_,splitCount h l⟩
  rw [← Int.natCast_add,(counts h).2,exactSlack h l]

#print axioms MC.Matching.exactOne
#print axioms MC.Matching.pressureEquality
#print axioms MC.Matching.frontier75
end MC.Matching
