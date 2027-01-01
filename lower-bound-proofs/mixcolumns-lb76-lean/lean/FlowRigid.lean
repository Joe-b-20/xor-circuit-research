import FlowAcross
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {T : Mask}
structure Exact (F : List Gate) (T : Mask) (r : Nat) : Prop where
  valid : Valid F
  small : routedCost F ≤ 90
  base : T ∈ stage F
  nz : T ≠ 0
  narrow : Narrow F whole T
  focus : affected F = [r]
  allPaid : 88 + Lens.saving F (active F seeAt) = routedCost F
  cover : ∀ t i h, Lens.entry F t i h → ∀ j, j ∈ usesAt F h → awayAt j t → i = j

theorem exact90 (p : Valid F) (v : routedCost F ≤ 90) (a : 0 < repeats F) :
    ∃ T r, Exact F T r := by
  obtain ⟨r,s,_⟩ := concentrated p a (by omega)
  obtain ⟨T,b,n,w⟩ := narrow90 p v a
  obtain ⟨t,i,h,e,d⟩ := startBit p a
  obtain ⟨j,k,f,l⟩ := pair p (tight90 p v) trivial e d
  have away (m : Nat) (g : Gate) (v : ¬Lens.live F m g) : ¬active F seeAt m g := by
    simp [activeView,v]
  have two := double (P:=active F seeAt) f.left f.lused (away _ _ f.first)
    f.right f.rused (away _ _ f.second) (fun eq => f.diff (congrArg Prod.snd eq))
  have hi := price p (ordinary p whole)
  refine ⟨T,r,p,v,b,n,w,s,by omega,?_⟩
  intro t a g y b u z
  have y1 : Lens.entry F t b g := ⟨y.1,u,z,y.2.2.2⟩
  have aux (a) (g : Gate) (o : Lens.entry F t a g) :
      a = i ∧ g = h ∨ a = j ∧ g = k := by
    simpa only [Prod.mk.injEq] using f.only _ _ trivial o.1 o.2.1 (lostEntry p o)
  have := f.diff
  rcases aux _ _ y with ⟨aa,ab⟩|⟨aa,ab⟩ <;> rcases aux _ _ y1 with ⟨ba,bb⟩|⟨ba,bb⟩
  · exact aa.trans ba.symm
  · exact (this (ab.symm.trans bb)).elim
  · exact (this (bb.symm.trans ab)).elim
  exact aa.trans ba.symm

theorem Exact.clean (q : Exact F T r) (t : j ∈ positions) (ne : block j ≠ r) :
    ¬crosses F (block j) := by
  intro c
  have m : block j ∈ affected F := List.mem_filter.mpr ⟨blockMem t,decide_eq_true c⟩
  rw [q.focus] at m;exact ne (List.mem_singleton.mp m)

theorem Exact.exterior (q : Exact F T r) (s : i ∈ positions) (t : j ∈ positions)
    (a : block i = r) (b : block j ≠ r) (m : x ∈ wires F) (n : x ≠ 0) (o : x ∉ stage F)
    (u : usedAt F i x) (v : usedAt F j x) :
    rest i x = T ∧ seeAt j x = x ∧ singleLane (seeAt i x) := by
  have e : block i ≠ block j := by omega
  have c := q.clean t b
  have z := withinBlock q.valid t c m o v
  have w := different q.valid s t e c m u v n o q.allPaid
  have nz : rest i x ≠ 0 := by
    intro zero;apply w;unfold rest at zero;bv_decide
  exact ⟨(q.narrow _ s trivial _ m u o).resolve_left nz,z,overlap s t e z⟩

theorem Exact.twoLosses (q : Exact F T r) (m : g ∈ F) (u : i ∈ usesAt F g)
    (v : ¬active F seeAt i g) : ∃ t, Lens.entry F t i g := by
  have cr : crosses F r := by
    have a : r ∈ affected F := by rw [q.focus];simp
    exact of_decide_eq_true (List.mem_filter.mp a).2
  obtain ⟨t,j,h,e,w,_⟩ := originIn q.valid cr
  obtain ⟨l,k,d,z⟩ := pair q.valid (tight90 q.valid q.small) trivial e w
  have aux (i h) (a : ¬Lens.live F i h) : ¬active F seeAt i h := by simp [activeView,a]
  have b := price q.valid (ordinary q.valid whole)
  have y := twoOnly (P:=active F seeAt) (by have := q.small;omega)
    d.left d.lused (aux _ _ d.first) d.right d.rused (aux _ _ d.second) d.diff m u v
  refine ⟨t,?_⟩
  simp only [Prod.mk.injEq] at y
  rcases y with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact z

/-- When a gate is charged at both ends of the same handoff, its
result must contain part of the receiving stripe. -/
theorem Exact.inside (q : Exact F T r) (d : dropHigh j) (m : g ∈ F)
    (u : j-1 ∈ usesAt F g) (v : j ∈ usesAt F g) :
    val g &&& stripe j ≠ 0 ∧ rest (j-1) (val g) = T ∧ seeAt j (val g) = val g := by
  have a : j=1 ∨ j=4 := by simpa [dropHigh] using d
  have l := (Bool.and_eq_true_iff.mp (List.mem_filter.mp u).2).1
  have nz : val g &&& stripe j ≠ 0 := by
    intro z
    obtain ⟨x,y⟩ := sameView d (by rw [(freeAt a).2.1];exact z)
    have p : pass F seeAt j (val g) := by
      simp only [pass,Bool.and_eq_true,beq_iff_eq];exact ⟨⟨⟨d,l⟩,x⟩,y⟩
    have bad : ¬active F seeAt j g := by simp [activeView,p]
    obtain ⟨t,e⟩ := q.twoLosses m v bad
    have := q.cover _ _ _ e _ u (prevAway d e.2.2.1)
    omega
  have s := (List.mem_filter.mp u).1
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have b := q.narrow _ s trivial _ w l (nonstage u)
  have f : Lens.window (j-1) &&& stripe j = 0 := by rcases a with rfl|rfl <;> decide
  have e : rest (j-1) (val g) = T := b.resolve_left (by
    intro z;apply nz;unfold rest seeAt at z;bv_decide)
  refine ⟨nz,e,?_⟩
  have h : Lens.window j = Lens.window (j-1) ||| stripe j := by rcases a with rfl|rfl <;> decide
  have b1 := q.narrow _ (List.mem_filter.mp v).1 trivial _ w
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp v).2).1 (nonstage v)
  unfold rest seeAt at e
  rcases b1 with b1|b1 <;> unfold rest seeAt at b1 <;> unfold seeAt <;> bv_decide

end
end MC.Cut.Strip.Flow
