import TrailShape
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask}

def Side (F : List Gate) (x : Mask) (i j : Nat) :=
  rest i x = 0 ∧ ((block i ≠ block j ∧ x ∈ stage F) ∨
    (dropHigh j ∧ i = j-1 ∧ x ∈ box (stage F) j F))

/-- One operand is T or a value on the same two-block path.
The other must be available before the clean group starts. -/
theorem splitInputs (q : Exact F T r) (v : Oriented F T g i j) :
    ∃ x y, ((g.1 = x ∧ g.2 = y) ∨ (g.1 = y ∧ g.2 = x)) ∧
      Side F y i j ∧ (x = T ∨ ∃ h, val h = x ∧
        Oriented F T h (place F x i) (place F x j) ∧
        block (place F x i) = block i ∧ block (place F x j) = block j) := by
  have aux (x y : Mask) (e : (g.1 = x ∧ g.2 = y) ∨ (g.1 = y ∧ g.2 = x))
      (dx : rest i x = T) (cy : rest i y = 0) : Side F y i j ∧ (x = g.1 ∨ x = g.2) ∧
        (x = T ∨ ∃ h ∈ F, 1 < weightAt F h ∧ val h = x) := by
    have l : x = g.1 ∨ x = g.2 := e.imp (fun h => h.1.symm) (fun h => h.2.symm)
    have b : y = g.1 ∨ y = g.2 := e.symm.imp (fun h => h.1.symm) (fun h => h.2.symm)
    have yside := sideValue q v b cy
    have m := v.1;have u := v.2.2.1;have w := v.2.2.2.1
    have s := (List.mem_filter.mp u).1;have t := (List.mem_filter.mp w).1
    obtain ⟨p1,p2⟩ := parents q.valid m
    obtain ⟨u1,u2⟩ := q.valid.closed _ m _ s (used u)
    obtain ⟨w1,w2⟩ := q.valid.closed _ m _ t (used w)
    have xwire : x ∈ wires F ∧ usedAt F i x ∧ usedAt F j x := by
      rcases l with rfl|rfl
      · exact ⟨p1,u1,w1⟩
      exact ⟨p2,u2,w2⟩
    have src := q.trace xwire.1 s t xwire.2.1 xwire.2.2 v.2.2.2.2.2 dx
    exact And.intro (show Side F y i j from ⟨cy,yside⟩) (And.intro l src)
  have h : ∃ x y, ((g.1 = x ∧ g.2 = y) ∨ (g.1 = y ∧ g.2 = x)) ∧
      rest i x = T ∧ rest i y = 0 := by
    rcases q.parts v.1 v.2.2.1 v.2.2.2.2.2.1 with ⟨k,z⟩|⟨z,k⟩
    · exact ⟨_,_,.inl ⟨rfl,rfl⟩,k,z⟩
    exact ⟨_,_,.inr ⟨rfl,rfl⟩,k,z⟩
  obtain ⟨x,y,e,l,b⟩ := h
  obtain ⟨n,w,o⟩ := aux x y e l b
  refine ⟨x,y,e,n,o.imp_right ?_⟩
  rintro ⟨h,m,d,rfl⟩
  exact ⟨h,rfl,align q v m d w,blockPlace _ _ _,blockPlace _ _ _⟩

theorem matchingChannel (q : Exact F T r) (c : Channel F whole T i h j k) :
    Channel F (atBlock r) T i h j k := by
  obtain ⟨t,w⟩ := bitOf q.nz
  have l := (portBit q.valid c.ports.left c.ports.lused (t:=t)).mp (by rw [c.left];exact w)
  have b := (portBit q.valid c.ports.right c.ports.rused (t:=t)).mp (by rw [c.right];exact w)
  have locate {a : Nat} {g : Gate} (e : Lens.entry F t a g) : block a = r := by
    obtain ⟨j,x,d,y,z⟩ := reaches (D:=atBlock (block a)) q.valid rfl e
    have f : Mark F t (j,x) := ⟨y.1,y.2.1,y.2.2.1,z⟩
    exact Eq.trans (Eq.symm d) (regionMark q f)
  exact ⟨q.base,q.nz,⟨locate l,locate b,c.ports.left,c.ports.lused,c.ports.right,
    c.ports.rused,c.ports.diff,c.ports.first,c.ports.second,fun a g _ =>
      c.ports.only a g trivial⟩,c.left,c.right,fun a s _ => q.narrow a s trivial⟩

theorem exitOrdinary (q : Exact F T r) (w : ExitAt F r T d) : weightAt F d.2 = 1 := by
  obtain ⟨t,h⟩ := bitOf q.nz
  have z := w.2.2.2.2.2.2.1 _ h
  have y : d ∈ collide F r t := by rw [z];simp
  obtain ⟨l,v⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp y).2
  have u : ¬1 < weightAt F d.2 := by
    intro e
    have t1 := occupied q h w.1 e
    simp [val,l,v] at t1
  have n := List.length_pos_of_mem w.2.1
  unfold weightAt at *;omega

end
end MC.Cut.Strip.Trail
