import LaneSites
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 1000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {j : Nat}

theorem doubleCount {L S : List Nat} (sub : L ⊆ S) (cap : ∀ j, L.count j ≤ 2) :
    L.length ≤ 2*S.length := by
  have exactSum (V : List Nat) (inside : V ⊆ S) :
      V.length ≤ (S.map fun j => V.count j).sum := by
    induction V with
    | nil => simp
    | cons x V ih =>
      obtain ⟨m,s⟩ := List.cons_subset.mp inside
      specialize ih s
      have add (T : List Nat) :
          (T.map fun j => (x::V).count j).sum =
          T.count x + (T.map fun j => V.count j).sum := by
        induction T with
        | nil => rfl
        | cons y T it =>
          by_cases e : x = y
          · subst x;simp [List.count_cons] at it ⊢;omega
          simp [List.count_cons,e,Ne.symm e] at it ⊢;omega
      rw [List.length_cons,add]
      have := List.count_pos_iff.mpr m
      omega
  have sumCap (T : List Nat) : (T.map fun j => L.count j).sum ≤ 2*T.length := by
    induction T with
    | nil => exact Nat.le_refl 0
    | cons y T ih =>
      have := cap y
      rw [List.map_cons,List.sum_cons,List.length_cons];omega
  exact Nat.le_trans (exactSum _ sub) (sumCap S)

def rich (t : Bool) (gs : List Gate) := (helpers t gs).filter fun h => rCount t gs h == 3

theorem richSize (t : Bool) (gs : List Gate) : ((rich t gs).length : Int) = stat t gs isFull := by
  unfold rich stat
  induction helpers t gs with
  | nil => rfl
  | cons h L ih =>
    rw [total_cons,← ih,List.filter_cons]
    by_cases e : rCount t gs h = 3 <;> simp [isFull,e] <;> omega

theorem active {h : Mask} (i : h ∈ rich t gs) : Rich t gs h :=
  ⟨(List.mem_filter.mp i).1,beq_iff_eq.mp (List.mem_filter.mp i).2⟩

theorem perSite (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1) (j : Nat) :
    ((rich t gs).map (site t) ++ reserve t gs).count j ≤ 2 := by
  obtain ⟨nd,_,used⟩ := reserved wf fr r
  rw [List.count_append,nd.count,List.count_eq_length_filter,List.filter_map,List.length_map]
  let C := (rich t gs).filter ((fun x => x == j) ∘ site t)
  change C.length + _ ≤ 2
  have d : C.Nodup := (((ndOdd fr).filter _).filter _).filter _
  have k (h) (m : h ∈ C) : Rich t gs h ∧ site t h = j :=
    ⟨active (List.mem_filter.mp m).1,beq_iff_eq.mp (List.mem_filter.mp m).2⟩
  match C with
  | [] | [_] => simp only [List.length_cons,List.length_nil];split <;> decide
  | h::u::V =>
    obtain ⟨a,i⟩ := k h (by simp)
    obtain ⟨b,v⟩ := k u (by simp)
    have ne : h ≠ u := fun e => (List.nodup_cons.mp d).1 (by simp [e])
    have sub : h::u::V ⊆ [h,u] := by
      intro w m
      obtain ⟨g,z⟩ := k w m
      have rw3 := g.2
      simpa using (pairRule wf fr a b ne i v).2 w g.1 z (by omega)
    have len := subLen d sub
    have no : j ∉ reserve t gs := fun m => notBoth wf fr a b ne i v (used _ m)
    rw [if_neg no,Nat.add_zero]
    exact len

def limitF (t : Bool) : Int := if t then 14 else 10
def limitS (t : Bool) : Int := if t then 3 else 2

/-- Conditional only on total boundary overflow. No size, depth, wiring,
or fixed choice of intermediate values is imposed here. -/
theorem budget (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1) :
    let s : Int := (saturated t gs (absent t gs)).length
    s ≤ limitS t ∧ stat t gs isFull + 2*s ≤ limitF t := by
  obtain ⟨nd,sub,_⟩ := reserved wf fr r
  have u := subLen nd sub
  have v := doubleCount (S:=sites t) (by
    intro j m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨_,p,rfl⟩ := List.mem_map.mp i
      exact located wf fr (active p)
    exact sub i) (perSite wf fr r)
  have w := targetsEnough wf fr t
  have a := richSize t gs
  simp only [reserve,List.length_append,List.length_map] at u v
  dsimp only
  cases t <;> simp only [limitS,limitF,sites,if_true,if_false,Bool.false_eq_true,
    List.length_nil,List.length_cons] at u v ⊢ <;> omega
end
#print axioms MC.Lane.budget
end MC.Lane
