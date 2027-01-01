import LensEdge
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

/-- A repeated value has an actual bit outside at least one charged window,
or an earlier repeated gate has this property. -/
theorem outside (p : Valid F) (a : 0 < repeats F) :
    ∃ g ∈ F, ∃ i ∈ usesAt F g, seeAt i (val g) ≠ val g := by
  have u : ∃ g ∈ F, 1 < weightAt F g := by
    apply Classical.byContradiction;intro n
    have z : (F.map (extraAt F)).sum = 0 := by
      apply zeros;intro x m
      obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
      have s : weightAt F g ≤ 1 := Nat.le_of_not_gt fun u => n ⟨g,l,u⟩
      unfold extraAt;omega
    unfold repeats at a;omega
  obtain ⟨g,m,t,h⟩ := first p (List.Subset.refl _) p.ok.1 p.fr u
  have q : Quiet F g.1 := fun k u e => Nat.le_of_not_gt fun l => h ⟨k,u,l,.inl e⟩
  have r : Quiet F g.2 := fun k u e => Nat.le_of_not_gt fun l => h ⟨k,u,l,.inr e⟩
  have n : val g ∉ stage F := by
    intro b
    have z : usesAt F g = [] := by
      apply List.filter_eq_nil_iff.mpr;intro j _ v
      simp [privateAt,(boxInfo _ j F).1 b] at v
    simp [weightAt,retained,b,z] at t
  refine ⟨g,m,?_⟩
  apply Classical.byContradiction;intro z
  have imp (i) (v : i ∈ usesAt F g) : seeAt i (val g) = val g :=
    Classical.byContradiction fun k => z ⟨i,v,k⟩
  have d : (usesAt F g).Nodup := (show positions.Nodup by decide).filter _
  rw [weightAt,retained,if_neg n,Nat.zero_add] at t
  apply Nat.not_le.mpr t;apply rare d
  intro i s j v l
  have c1 := imp _ s;have c2 := imp _ v
  unfold seeAt at c1 c2
  obtain ⟨a,u⟩ := List.mem_filter.mp s
  obtain ⟨b,v⟩ := List.mem_filter.mp v
  obtain ⟨d1,e1⟩ := p.closed g m i a (Bool.and_eq_true_iff.mp u).1
  obtain ⟨d2,e2⟩ := p.closed g m j b (Bool.and_eq_true_iff.mp v).1
  have y := noShift p a b l (allWires p.ok.1 m (by simp [eqn] : g.1 ∈ eqn g)) d1 d2 q
  have w := noShift p a b l (allWires p.ok.1 m (by simp [eqn] : g.2 ∈ eqn g)) e1 e2 r
  by_cases o : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)
  · have d : dropHigh j := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have b1 : g.1 ∈ box (stage F) j F := y.elim (fun k => (boxInfo _ _ _).1 k) And.right
    have b2 : g.2 ∈ box (stage F) j F := w.elim (fun k => (boxInfo _ _ _).1 k) And.right
    have e : window i &&& paidMask j = 0 := by rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have c : val g &&& paidMask j = 0 := by bv_decide
    simp [privateAt,acceptAll m b1 b2 d c p.ok.1 p.fr] at v
  obtain ⟨k,ok,f⟩ := (pairWindow a b l).resolve_left o
  have y1 := y.resolve_right (fun w => o w.1)
  have z1 := w.resolve_right (fun w => o w.1)
  exact n (keepAll m y1 z1 (laneOf ok (by bv_decide)) p.ok.1 p.fr)

variable {t : Nat}
def awayAt (i t : Nat) := (window i).getLsbD t = false
theorem getBit (h : seeAt i x ≠ x) : ∃ t, awayAt i t ∧ x.getLsbD t := by
  apply Classical.byContradiction;intro r
  apply h;apply BitVec.eq_of_getLsbD_eq;intro k _
  rw [seeAt,BitVec.getLsbD_and]
  cases a : (window i).getLsbD k
  · have y : x.getLsbD k = false := Bool.eq_false_iff.mpr (fun u => r ⟨k,a,u⟩)
    simp [y]
  simp

theorem prevAway (d : dropHigh i) (a : awayAt i t) : awayAt (i-1) t := by
  have h : window i = window (i-1) ||| stripe i := by
    have b : i = 1 ∨ i = 4 := by simpa [dropHigh] using d
    rcases b with rfl|rfl <;> decide
  unfold awayAt at *
  rw [h,BitVec.getLsbD_or] at a;simp at a;exact a.1

theorem moved (a : awayAt i t) : awayAt (place F x i) t := by
  rw [place];split
  next h => exact prevAway h.1 a
  exact a

theorem boxOut (d : dropHigh i) (h : x ∈ box (stage F) i F) (m : x ∉ stage F) :
    x &&& stripe i = 0 := by
  have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
  have b := (boxInfo (stage F) i F).2.1
  rw [if_pos d] at b
  rw [←(freeAt a).2.1];exact (b _ h).resolve_left m

theorem offTarget (s : i ∈ positions) (a : awayAt i t) (m : x ∈ primary (col i)) :
    x.getLsbD t = false := by
  have h := congrArg (fun z : Mask => z.getLsbD t) (dest s m)
  unfold awayAt at a
  simpa [seeAt,a] using h.symm

def entry (F : List Gate) (t i : Nat) (g : Gate) :=
  g ∈ F ∧ i ∈ usesAt F g ∧ awayAt i t ∧
  ((g.1 ∈ stage F ∧ g.1.getLsbD t) ∨ (g.2 ∈ stage F ∧ g.2.getLsbD t))

theorem lostEntry (p : Valid F) (e : entry F t i g) : ¬live F i g := by
  obtain ⟨_,s,a,b⟩ := e
  have lost (x) (m : x ∈ stage F) (u : x.getLsbD t) : seeAt i x = 0 := by
    apply Classical.byContradiction;intro n
    have k := congrArg (fun z : Mask => z.getLsbD t)
      (intact (List.mem_filter.mp s).1 ((stageInfo p.fr).2.2.1 _ m) n)
    unfold awayAt at a
    simp [seeAt,a,u] at k
  intro l
  simp only [live,Bool.and_eq_true,bne_iff_ne] at l
  obtain ⟨⟨⟨d,f⟩,_⟩,_⟩ := l
  rcases b with b|b
  · exact d (lost _ b.1 b.2)
  exact f (lost _ b.1 b.2)

end
end MC.Cut.Strip.Lens
