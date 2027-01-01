import FlowShape
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {T : Mask}

/-- Any repeated value contains every bit of the same nonzero T. -/
theorem Exact.contains (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g) :
    val g &&& T = T := by
  obtain ⟨i,j,_,_,_,⟨a,_⟩,_⟩ := q.two m e
  unfold rest seeAt at a;bv_decide

theorem Exact.noTwo (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g)
    (a : h ∈ F) (b : 1 < weightAt F h) (c : Child h g)
    (v : k ∈ F) (w : 1 < weightAt F k) (d : Child k g) : h = k := by
  have y := q.contains m e
  have z := q.contains a b
  have l := q.contains v w
  have n := q.nz
  apply sameGate q.valid.fr v a
  unfold val at y
  rcases c with c|c <;> rcases d with d|d <;> bv_decide

theorem placedView (x : Mask) (n : x ∉ stage F) (i : Nat) :
    seeAt (place F x i) x = seeAt i x := by
  rw [place];split
  next l =>
    have a : i=1 ∨ i=4 := by simpa [dropHigh] using l.1
    exact (sameView l.1 (by rw [(freeAt a).2.1];exact boxOut l.1 l.2 n)).1.symm
  rfl

theorem Exact.trace (q : Exact F T r) (m : x ∈ wires F) (s : i ∈ positions)
    (t : j ∈ positions) (u : usedAt F i x) (v : usedAt F j x) (d : Split T i j g)
    (b : rest i x = T) : x = T ∨ ∃ h ∈ F, 1 < weightAt F h ∧ val h = x := by
  by_cases a : x ∈ stage F
  · rcases splitStage q.valid s a with z|z
    · exact (q.nz (b.symm.trans z)).elim
    exact .inl (z.symm.trans b)
  have ne : place F x i ≠ place F x j := by
    intro h
    have z : seeAt i x = seeAt j x :=
      (placedView x a i).symm.trans ((congrArg (fun l => seeAt l x) h).trans (placedView x a j))
    obtain ⟨l,r⟩ := d
    have n := q.nz
    unfold rest at l b;unfold seeAt at l r b z
    bv_decide
  obtain ⟨h,y,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
    (fun z => a ((stageInfo q.valid.fr).1 z)))
  right;refine ⟨h,y,?_,rfl⟩
  apply Nat.lt_of_not_ge;intro z
  unfold weightAt at z
  exact ne (uniq (by omega : (usesAt F h).length ≤ 1) (charged s u a) (charged t v a))

theorem Exact.parent (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g) :
    (g.1 = T ∨ g.2 = T) ∨ touches F g := by
  obtain ⟨i,j,u,v,_,d,_⟩ := q.two m e
  obtain ⟨s,l⟩ := List.mem_filter.mp u
  obtain ⟨t,b⟩ := List.mem_filter.mp v
  obtain ⟨a1,a2⟩ := q.valid.closed g m i s (Bool.and_eq_true_iff.mp l).1
  obtain ⟨b1,b2⟩ := q.valid.closed g m j t (Bool.and_eq_true_iff.mp b).1
  obtain ⟨p1,p2⟩ := parents q.valid m
  rcases q.parts m u d.1 with ⟨y,_⟩|⟨_,y⟩
  · rcases q.trace p1 s t a1 b1 d y with z|⟨h,c,o,w⟩
    · exact .inl (.inl z)
    exact .inr ⟨h,c,o,.inl w⟩
  rcases q.trace p2 s t a2 b2 d y with z|⟨h,c,o,w⟩
  · exact .inl (.inr z)
  exact .inr ⟨h,c,o,.inr w⟩

theorem Exact.fixedRoot (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g)
    (z : g.1 = T ∨ g.2 = T) :
    ¬touches F g ∧ ∃ t i, Lens.entry F t i g := by
  have a := q.contains m e
  have n := q.nz
  constructor
  · rintro ⟨h,l,y,w⟩
    have c := q.contains l y
    have d : val h ≠ T := fun f => Lens.offStage y (f.symm ▸ q.base)
    unfold val at a
    rcases z with z|z <;> rcases w with w|w <;> bv_decide
  obtain ⟨i,j,u,_,_,⟨b,_⟩,_⟩ := q.two m e
  have o : seeAt i (val g) ≠ val g := by
    intro k;apply q.nz;rw [←b,rest,k];simp
  obtain ⟨t,w,d⟩ := getBit o
  have bit : T.getLsbD t := by rw [←b];exact restBit.mpr ⟨w,d⟩
  refine ⟨t,i,m,u,w,?_⟩
  rcases z with z|z
  · left;rw [z];exact ⟨q.base,bit⟩
  right;rw [z];exact ⟨q.base,bit⟩

def TreeLaw (F : List Gate) (T : Mask) (a b : Gate) :=
  ∀ g ∈ F, 1 < weightAt F g →
    weightAt F g = 2 ∧ val g &&& T = T ∧
    ((g = a ∨ g = b) ∧ (g.1 = T ∨ g.2 = T) ∧ ¬touches F g ∨
      ∃ h ∈ F, 1 < weightAt F h ∧ Child h g ∧
        ∀ k ∈ F, 1 < weightAt F k → Child k g → k = h)

theorem forest (p : Valid F) (v : routedCost F ≤ 90) (a : 0 < repeats F) :
    ∃ T r i h j k, Exact F T r ∧ Channel F whole T i h j k ∧ TreeLaw F T h k := by
  obtain ⟨T,r,q⟩ := exact90 p v a
  obtain ⟨t,i,h,d,l⟩ := startBit p a
  obtain ⟨j,k,c,b⟩ := pair p (tight90 p v) trivial d l
  obtain ⟨n,w⟩ := oneMask p (tight90 p v) c d
  have eq : incoming F i h = T := by
    have x : val h ∈ wires F := tailVal (List.mem_map_of_mem d.1)
    obtain ⟨s,u⟩ := List.mem_filter.mp d.2.1
    have y := (Bool.and_eq_true_iff.mp u).1
    have z : rest i (val h) ≠ 0 := by
      intro e
      have k : (rest i (val h)).getLsbD t := restBit.mpr ⟨d.2.2.1,l⟩
      simp [e] at k
    have left := narrow p (tight90 p v) c rfl w i s trivial _ x y (nonstage d.2.1)
    have right := q.narrow i s trivial _ x y (nonstage d.2.1)
    exact (left.resolve_left z).symm.trans (right.resolve_left z)
  refine ⟨T,r,i,h,j,k,q,⟨q.base,q.nz,c,eq,(sameIn p (tight90 p v) c).symm.trans eq,q.narrow⟩,?_⟩
  intro g m e
  obtain ⟨_,_,_,_,_,_,_,y⟩ := q.two m e
  refine ⟨y,q.contains m e,?_⟩
  rcases q.parent m e with f|⟨w,z,u,b⟩
  · obtain ⟨s,t,l,d⟩ := q.fixedRoot m e f
    left;refine ⟨?_,f,s⟩
    exact (c.only l g trivial m d.2.1 (lostEntry p d)).imp (congrArg Prod.snd) (congrArg Prod.snd)
  right;exact ⟨w,z,u,b,fun k v x j => q.noTwo m e v x j z u b⟩

#print axioms forest

end
end MC.Cut.Strip.Flow
