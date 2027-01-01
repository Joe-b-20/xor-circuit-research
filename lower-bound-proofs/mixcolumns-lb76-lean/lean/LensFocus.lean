import LensLocal
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

theorem withinBlock (p : Valid F) (s : i ∈ positions) (c : ¬crosses F (block i))
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) : seeAt i x = x := by
  have l := (List.mem_append.mp m).resolve_right fun e => n ((stageInfo p.fr).1 e)
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp l
  have d := charged s u n
  have y : seeAt (place F (val g) i) (val g) = val g :=
    Classical.byContradiction fun e => c ⟨_,g,h,d,blockPlace _ _ _,e⟩
  rw [place] at y;split at y
  next a =>
    have v : i = 1 ∨ i = 4 := by simpa [dropHigh] using a.1
    have b := boxOut a.1 a.2 n
    have e := (freeAt v).2.1
    rw [← e] at b
    rw [(sameView a.1 b).1];exact y
  exact y

/-- Two groups in unaffected blocks can share nonstage values only
through one of the two included handoffs. -/
theorem commonClean (p : Valid F) (s : i ∈ positions) (t : j ∈ positions) (l : i < j)
    (a : ¬crosses F (block i)) (b : ¬crosses F (block j))
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) :
    x ∈ stage F ∨ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∧ x ∈ box (stage F) j F := by
  let P := fun z => usedAt F i z → usedAt F j z →
    z ∈ stage F ∨ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∧ z ∈ box (stage F) j F
  suffices P x from this u v
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun y d _ _ _ => .inl ((stageInfo p.fr).1 d)
  intro g y z w r d
  by_cases n : val g ∈ stage F
  · exact .inl n
  have e : val g ∈ wires F := tailVal (List.mem_map_of_mem (f:=val) y)
  have k := withinBlock p s a e n r
  have q := withinBlock p t b e n d
  unfold seeAt at k q
  obtain ⟨d1,e1⟩ := p.closed g y i s r
  obtain ⟨d2,e2⟩ := p.closed g y j t d
  have v1 := z d1 d2;have v2 := w e1 e2
  by_cases o : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)
  · have h : dropHigh j := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have b1 : g.1 ∈ box (stage F) j F := v1.elim (fun m => (boxInfo _ _ _).1 m) And.right
    have b2 : g.2 ∈ box (stage F) j F := v2.elim (fun m => (boxInfo _ _ _).1 m) And.right
    have i1 : window i &&& paidMask j = 0 := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have c : val g &&& paidMask j = 0 := by bv_decide
    exact .inr ⟨o,acceptAll y b1 b2 h c p.ok.1 p.fr⟩
  obtain ⟨k1,ok,f⟩ := (pairWindow s t l).resolve_left o
  have y1 := v1.resolve_right (fun w => o w.1)
  have z1 := v2.resolve_right (fun w => o w.1)
  exact .inl (keepAll y y1 z1 (laneOf ok (by bv_decide)) p.ok.1 p.fr)

theorem atMostOne (p : Valid F) (m : g ∈ F) :
    ((usesAt F g).filter fun i => decide (¬crosses F (block i))).length ≤ 1 := by
  apply rare (((show positions.Nodup by decide).filter _).filter _)
  intro i u j v l
  obtain ⟨r,a⟩ := List.mem_filter.mp u
  obtain ⟨d,b⟩ := List.mem_filter.mp v
  obtain ⟨s,u⟩ := List.mem_filter.mp r
  obtain ⟨t,y⟩ := List.mem_filter.mp d
  have h := commonClean p s t l (of_decide_eq_true a) (of_decide_eq_true b)
    (tailVal (List.mem_map_of_mem m)) (Bool.and_eq_true_iff.mp u).1 (Bool.and_eq_true_iff.mp y).1
  have z := (h.resolve_left (nonstage r)).2
  simp [privateAt,z] at y

theorem offStage (e : 1 < weightAt F g) : val g ∉ stage F := by
  intro n
  have z : usesAt F g = [] := by
    apply List.filter_eq_nil_iff.mpr;intro j _ v
    simp [privateAt,(boxInfo _ j F).1 n] at v
  simp [weightAt,retained,n,z] at e

theorem memberBlock (p : Valid F) (m : g ∈ F) (e : 1 < weightAt F g) :
    ∃ i ∈ usesAt F g, block i ∈ affected F := by
  apply Classical.byContradiction;intro h
  have n := offStage e
  have a := atMostOne p m
  have b : (usesAt F g).filter (fun i => decide (¬crosses F (block i))) = usesAt F g := by
    apply List.filter_eq_self.mpr
    intro i v
    exact decide_eq_true (fun y => h ⟨i,v,List.mem_filter.mpr
      ⟨blockMem (List.mem_filter.mp v).1,decide_eq_true y⟩⟩)
  rw [b] at a
  rw [weightAt,retained,if_neg n] at e;omega

theorem concentrated (p : Valid F) (a : 0 < repeats F) (b : routedCost F ≤ 91) :
    ∃ r, affected F = [r] ∧
      ∀ g ∈ F, 1 < weightAt F g → ∃ i ∈ usesAt F g, block i = r := by
  have d := spread p;have e := anyBad p a
  have k : ∃ r, affected F = [r] := by
    generalize affected F = M at d e ⊢
    match M with
    | [] => simp at e
    | [r] => exact ⟨r,rfl⟩
    | _::_::_ => simp only [List.length_cons] at d;omega
  obtain ⟨r,t⟩ := k
  refine ⟨r,t,?_⟩
  intro g m e
  obtain ⟨i,u,l⟩ := memberBlock p m e
  rw [t] at l;exact ⟨i,u,List.mem_singleton.mp l⟩

#print axioms concentrated

end
end MC.Cut.Strip.Lens
