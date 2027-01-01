import PortalsSplit
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
theorem Profile.together (q : Profile F r t₁ t₂ D) (s : i ∈ positions) (t : j ∈ positions) (l : i < j)
    (a : ¬dark r t₁ t₂ i) (b : ¬dark r t₁ t₂ j)
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) :
    x ∈ stage F ∨ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∧ x ∈ box (stage F) j F := by
  have p := q.ok
  let P := fun z => usedAt F i z → usedAt F j z →
    z ∈ stage F ∨ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∧ z ∈ box (stage F) j F
  suffices P x from this u v
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun y d _ _ _ => .inl ((stageInfo p.fr).1 d)
  intro g y z w r d
  by_cases n : val g ∈ stage F
  · exact .inl n
  have e : val g ∈ wires F := tailVal (List.mem_map_of_mem (f:=val) y)
  have k := q.clear s a e r n
  have q := q.clear t b e d n
  unfold seeAt at k q
  obtain ⟨d1,e1⟩ := p.closed g y i s r
  obtain ⟨d2,e2⟩ := p.closed g y j t d
  have v1 := z d1 d2;have v2 := w e1 e2
  by_cases o : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)
  · have h : dropHigh j := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have b1 : g.1 ∈ box (stage F) j F := v1.elim (fun m => (boxInfo _ _ _).1 m) And.right
    have b2 : g.2 ∈ box (stage F) j F := v2.elim (fun m => (boxInfo _ _ _).1 m) And.right
    have i1 : Lens.window i &&& paidMask j = 0 := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have c : val g &&& paidMask j = 0 := by bv_decide
    exact .inr ⟨o,acceptAll y b1 b2 h c p.ok.1 p.fr⟩
  obtain ⟨k1,ok,f⟩ := (pairWindow s t l).resolve_left o
  have y1 := v1.resolve_right (fun w => o w.1)
  have z1 := v2.resolve_right (fun w => o w.1)
  exact .inl (keepAll y y1 z1 (laneOf ok (by bv_decide)) p.ok.1 p.fr)


theorem Profile.opposed (q : Profile F r s t D) (m : g ∈ F)
    (u : i ∈ usesAt F g) (v : j ∈ usesAt F g) (l : i < j) :
    dark r s t i ≠ dark r s t j := by
  intro e
  have b := (List.mem_filter.mp v).2
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have a := (List.mem_filter.mp u).1
  have c := (List.mem_filter.mp v).1
  suffices val g ∈ box (stage F) j F by simp [privateAt,this] at b
  by_cases y : dark r s t j
  · have z := beq_iff_eq.mp (Bool.and_eq_true_iff.mp y).1
    have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (e.trans y)).1
    rcases sameBlock a c (by omega) (h.trans z.symm) with ⟨d,k⟩|⟨_,k⟩
    · exact q.allBox d y w (k ▸ used u)
    omega
  exact ((q.together a c l (by rw [e];exact y) y w (used u) (used v)).resolve_left
    (nonstage u)).2

theorem Profile.two (q : Profile F r s t D) (m : g ∈ F) :
    (usesAt F g).length ≤ 2 := by
  have h := fun i a j b l => q.opposed m (i:=i) a (j:=j) b l
  have nd : (usesAt F g).Nodup := (show positions.Nodup by decide).filter _
  have diff (i) (u : i ∈ usesAt F g) (j) (v : j ∈ usesAt F g) (o : i ≠ j) :
      dark r s t i ≠ dark r s t j := by
    rcases Nat.lt_or_gt_of_ne o with l|l
    · exact h i u j v l
    exact Ne.symm (h j v i u l)
  match e : usesAt F g with
  | [] | [_] | [_,_] => simp
  | i::j::k::_ =>
    rw [e] at nd
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have a := diff i (by simp [e]) j (by simp [e]) nd.1.1
    have b := diff i (by simp [e]) k (by simp [e]) nd.1.2.1
    have c := diff j (by simp [e]) k (by simp [e]) nd.2.1.1
    bv_decide

end
end MC.Cut.Strip.Portals
