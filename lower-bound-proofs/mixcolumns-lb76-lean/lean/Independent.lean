import LaneLinks
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2400000
attribute [local irreducible] core helpers
noncomputable section
variable {t : Bool} {gs : List Gate} {A B : Diagram} {l d : Mask}

def loaded (t : Bool) (gs : List Gate) := saturated t gs (absent t gs)

theorem indexOf (a : A ∈ atlas t) : (A.1,A.2.1) ∈ catalogue t :=
  Std.HashSet.mem_toList.mpr (Std.HashSet.mem_ofList.mpr
    (List.contains_iff_mem.mpr (List.mem_map.mpr ⟨A,a,rfl⟩)))

theorem noPair (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1)
    (m : l ∈ loaded t gs) (n : d ∈ loaded t gs) (ne : l ≠ d) :
    l ^^^ d ∉ pairs (core t) := by
  obtain ⟨i,x⟩ := List.mem_filter.mp m
  obtain ⟨j,y⟩ := List.mem_filter.mp n
  obtain ⟨A,a,rfl,u⟩ := atlasComplete wf fr i (of_decide_eq_true x)
  obtain ⟨B,b,rfl,v⟩ := atlasComplete wf fr j (of_decide_eq_true y)
  have diff : A.1 ≠ B.1 := by
    intro eq
    have p := u.2.1
    rw [eq] at p
    exact ne (identified wf fr i p v.2.1)
  have e := List.all_eq_true.mp (List.all_eq_true.mp (separateOK t) _ (indexOf a)) _ (indexOf b)
  have f := apart wf fr r a u b v
  have g := apart wf fr r b v a u
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at e
  rcases e with ((z|z)|z)|z
  · exact False.elim (diff z)
  · exact False.elim (f z)
  · exact False.elim (g z)
  intro h
  exact Bool.eq_false_iff.mp z (Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr h)))

theorem independent (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1)
    (m : l ∈ loaded t gs) (n : d ∈ loaded t gs) (ne : l ≠ d) :
    ¬ Five.Link t gs l d := by
  rintro ⟨h,_,⟨a,ma,g,_,pg⟩,b,mb,k,_,pk⟩
  have e := eqn_xor pg
  have f := eqn_xor pk
  apply noPair wf fr r m n ne
  rw [show l ^^^ d = a ^^^ b by bv_decide]
  exact in_pairs ma mb

theorem missingPairs (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1) :
    (usedPairs t gs (helpers t gs)).length + pairCost (loaded t gs).length ≤
      pairCost (absent t gs).length := by
  let S := loaded t gs
  have nd : (absent t gs).Nodup := (evenND fr).filter _
  have dn : S.Nodup := nd.filter _
  have sub : S ⊆ absent t gs := fun _ i => (List.mem_filter.mp i).1
  have dl (h : Mask) : (missLinks t gs h).Nodup := nd.filter _
  have info {p : Mask × Mask} (m : p ∈ usedPairs t gs (helpers t gs)) :
      p ∈ ordered (absent t gs) (absent t gs) ∧ Five.Link t gs p.1 p.2 := by
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp m
    obtain ⟨a,b,c⟩ := (orderMem (dl h)).mp i
    obtain ⟨ma,x⟩ := linkMem.mp a
    obtain ⟨mb,y⟩ := linkMem.mp b
    exact ⟨(orderMem nd).mpr ⟨ma,mb,c⟩,h,mh,x,y⟩
  have d : (usedPairs t gs (helpers t gs) ++ ordered S S).Nodup := by
    refine List.nodup_append.mpr ⟨Five.usedND wf fr t,orderND dn dn,?_⟩
    intro p i q j eq
    subst q
    obtain ⟨a,b,e⟩ := (orderMem dn).mp j
    exact independent wf fr r a b e.symm (info i).2
  have q : usedPairs t gs (helpers t gs) ++ ordered S S ⊆ ordered (absent t gs) (absent t gs) := by
    intro p i
    rcases List.mem_append.mp i with m|m
    · exact (info m).1
    obtain ⟨a,b,e⟩ := (orderMem dn).mp m
    exact (orderMem nd).mpr ⟨sub a,sub b,e⟩
  have h := subLen d q
  rw [List.length_append,orderSize,orderSize] at h
  change (usedPairs t gs (helpers t gs)).length + pairCost S.length ≤ _
  unfold pairCost; omega
end
#print axioms MC.Lane.missingPairs
end MC.Lane
