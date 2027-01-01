import SeparatedBills
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Dense
set_option maxHeartbeats 4200000
set_option maxRecDepth 7500

noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}

theorem incompatible (wf : wellFormed gs) (fr : Fresh gs) {x y : Mask}
    (m : x ∈ loaded false gs) (h : item y ∈ heavy) : ¬ Five.Link false gs x y := by
  obtain ⟨i,s⟩ := List.mem_filter.mp m
  obtain ⟨A,a,rfl,_⟩ := atlasComplete wf fr i (of_decide_eq_true s)
  have k := List.all_eq_true.mp (List.all_eq_true.mp catalogueCheck.2 _ (indexOf a)) _ h
  simp only [Bool.not_eq_true'] at k
  exact fun p => Bool.eq_false_iff.mp k (Dense.near p)

/-- A nonempty set of saturated positions always uses at least one more
site than its cardinality, even when consecutive positions overlap. -/
theorem unionSites (wf : wellFormed gs) (fr : Fresh gs) (t : Bool)
    (p : 0 < (loaded t gs).length) :
    ∃ W : List Nat, W.Nodup ∧ W ⊆ sites t ∧ (∀ j ∈ W, Used t gs j) ∧
      (loaded t gs).length+1 ≤ W.length := by
  let T := targets t gs
  have n : T.Nodup := (show (lanes t).Nodup by cases t <;> decide).filter _
  have u : (loaded t gs).length ≤ T.length := targetsEnough wf fr t
  have get (x) (m : x ∈ T) : x ∈ lanes t ∧ ∃ A ∈ atlas t, Live t gs A ∧ A.1 = x := by
    obtain ⟨i,j⟩ := List.mem_filter.mp m
    obtain ⟨_,_,_,v⟩ := of_decide_eq_true j
    exact ⟨i,v⟩
  have first (V : List Nat) (ne : 0 < V.length) :
      ∃ j ∈ V, ∀ k ∈ V, index t j ≤ index t k := by
    induction V with
    | nil => contradiction
    | cons x V ih =>
      by_cases e : V = []
      · subst V;exact ⟨x,by simp,by simp⟩
      obtain ⟨y,m,l⟩ := ih (List.length_pos_of_mem (List.exists_mem_of_ne_nil _ e).choose_spec)
      by_cases b : index t x ≤ index t y
      · exact ⟨x,List.mem_cons_self,by
          intro k h;rcases List.mem_cons.mp h with rfl|h
          · exact Nat.le_refl _
          exact Nat.le_trans b (l k h)⟩
      exact ⟨y,List.mem_cons_of_mem _ m,by
        intro k h;rcases List.mem_cons.mp h with rfl|h
        · omega
        exact l k h⟩
  obtain ⟨x,m,l⟩ := first T (by omega)
  obtain ⟨a,A,b,v,i⟩ := get x m
  have z : prevSite t x ∉ T := by
    intro k
    have r := (line t _ (get _ k).1 x a).2 rfl
    have := l _ k;omega
  refine ⟨prevSite t x :: T,List.nodup_cons.mpr ⟨z,n⟩,?_,?_,by rw [List.length_cons];omega⟩
  · intro j w
    rcases List.mem_cons.mp w with rfl|w
    · exact (grid t x a).2.1
    exact (grid t _ (get _ w).1).1
  intro j w
  rcases List.mem_cons.mp w with rfl|w
  · exact ⟨A,b,v,.inr (congrArg _ i)⟩
  obtain ⟨_,B,k,r,e⟩ := get _ w
  exact ⟨B,k,r,.inl e⟩

theorem perUnion (wf : wellFormed gs) (fr : Fresh gs) {W : List Nat} (nd : W.Nodup) (used : ∀ j ∈ W, Used t gs j) (j : Nat) :
    ((rich t gs).map (site t) ++ W).count j ≤ 2 := by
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
    have no : j ∉ W := fun m => notBoth wf fr a b ne i v (used _ m)
    rw [if_neg no,Nat.add_zero]
    exact len

theorem unionBudget (wf : wellFormed gs) (fr : Fresh gs) (t : Bool)
    (p : 0 < (loaded t gs).length) :
    stat t gs isFull + ((loaded t gs).length : Int) + 1 ≤ limitF t := by
  obtain ⟨W,d,s,u,k⟩ := unionSites wf fr t p
  have v := doubleCount (S:=sites t) (by
    intro j m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨_,r,rfl⟩ := List.mem_map.mp i
      exact located wf fr (active r)
    exact s i) (perUnion wf fr d u)
  have a := richSize t gs
  rw [List.length_append,List.length_map] at v
  cases t <;> simp only [limitF,sites,if_true,if_false,Bool.false_eq_true,
    List.length_nil,List.length_cons] at v ⊢ <;> omega
end
#print axioms MC.Lane.unionBudget
#print axioms MC.Lane.incompatible
end MC.Lane
