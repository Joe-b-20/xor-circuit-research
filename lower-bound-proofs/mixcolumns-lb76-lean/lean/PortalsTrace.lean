import PortalsReach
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
theorem originUse (p : Valid F) (t : t₁ ∈ positions) (extra : usedAt F t₁ x) (l : Linear f) (w : wellFormed G) (a : G ⊆ F)
    (s : i ∈ positions) (m : x ∈ wires G) (u : usedAt F i x) (v : label F f i x) :
    ∃ j g, g ∈ G ∧ j ∈ usesAt F g ∧ block j = block i ∧ j ≤ i ∧ usedAt F t₁ (val g) ∧ f (incoming F j g) := by
  induction G generalizing i x with
  | nil =>
    have n := (stageInfo p.fr).1 m
    simp only [label,residue,if_pos n,l.zero,Bool.false_eq_true] at v
  | cons g G ih =>
    obtain ⟨⟨a1,a2⟩,w1⟩ := wf_cons.mp w
    obtain ⟨mg,b⟩ := List.cons_subset.mp a
    have ret (j h) (d : h ∈ G) (v : j ∈ usesAt F h) (eq : block j = block i)
        (k : j ≤ i) (ex : usedAt F t₁ (val h)) (y : f (incoming F j h)) :
        ∃ j h, h ∈ g::G ∧ j ∈ usesAt F h ∧ block j = block i ∧ j ≤ i ∧ usedAt F t₁ (val h) ∧ f (incoming F j h) :=
      ⟨_,_,List.mem_cons_of_mem _ d,v,eq,k,ex,y⟩
    rcases List.mem_cons.mp m with rfl|m
    · have n : val g ∉ stage F := by intro h;simp only [label,residue,if_pos h,l.zero,Bool.false_eq_true] at v
      let k := place F (val g) i
      have c : k ∈ usesAt F g := charged s u n
      have d : block k = block i := blockPlace _ _ _
      have h : k ≤ i := by unfold k place;split <;> omega
      have e : label F f k (val g) := (movedLabel _ _ _ _).trans v
      rw [rule l c] at e
      by_cases y : f (incoming F k g)
      · exact ⟨_,_,List.mem_cons_self,c,d,h,extra,y⟩
      have k1 := (List.mem_filter.mp c).1
      obtain ⟨r1,r2⟩ := p.closed g mg k k1 (used c)
      have o : label F f k g.1 ∨ label F f k g.2 := by
        by_cases t : label F f k g.1
        · exact .inl t
        simp [y,t] at e;exact .inr e
      obtain ⟨aa,bb⟩ := p.closed g mg _ t extra
      rcases o with z|z
      · obtain ⟨j,x,m,u,bj,jk,ex,r⟩ := ih aa w1 b k1 a1 r1 z
        exact ret _ _ m u (bj.trans d) (Nat.le_trans jk h) ex r
      obtain ⟨j,x,m,u,bj,jk,ex,r⟩ := ih bb w1 b k1 a2 r2 z
      exact ret _ _ m u (bj.trans d) (Nat.le_trans jk h) ex r
    obtain ⟨j,y,d,c,h,k,ex,b⟩ := ih extra w1 b s m u v
    exact ret j y d c h k ex b

theorem Profile.seen (q : Profile F r s t D) (a : i ∈ positions) (o : dark r s t i)
    (b : j ∈ positions) (l : ¬dark r s t j) (m : x ∈ wires F) (u : usedAt F i x)
    (v : usedAt F j x) (n : x ∉ stage F) (nz : rest i x ≠ 0) :
    ∃ a ∈ arrivals F r, seeAt j (val a.2) = val a.2 := by
  obtain ⟨t',h⟩ := bitOf nz
  have lab : label F (coordinate t') i x := by simpa [label,coordinate,residue,n] using h
  obtain ⟨k,g,y,z,w,_,k1,d⟩ := originUse q.ok b v (readBit t') q.ok.ok.1
    (List.Subset.refl _) a m u lab
  have e := w.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp o).1)
  exact ⟨(k,g),(fromEntry q.ok (a:=(k,g)) (t:=t') (entryMem.mpr
    ⟨e,(portBit q.ok y z).mp d⟩)).1,
    q.clear b l (tailVal (List.mem_map_of_mem y)) k1 (nonstage z)⟩

end
end MC.Cut.Strip.Portals
