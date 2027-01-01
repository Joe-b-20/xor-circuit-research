import FlowThree
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

/-- A pair of charges which exhausts the ordinary projection losses. -/
structure Pair (F : List Gate) (D : Region) (i : Nat) (h : Gate) (j : Nat) (k : Gate) : Prop where
  oi : D (block i)
  oj : D (block j)
  left : h ∈ F
  lused : i ∈ usesAt F h
  right : k ∈ F
  rused : j ∈ usesAt F k
  diff : h ≠ k
  first : ¬Lens.live F i h
  second : ¬Lens.live F j k
  only : ∀ r g, D (block r) → g ∈ F → r ∈ usesAt F g → ¬Lens.live F r g →
    (r,g) = (i,h) ∨ (r,g) = (j,k)

theorem pair (p : Valid F) (b : Tight F D) (oi : D (block i)) (e : Lens.entry F t i h)
    (v : (val h).getLsbD t) : ∃ j k, Pair F D i h j k ∧ Lens.entry F t j k := by
  obtain ⟨j,k,oj,f,n⟩ := twice p b oi e v
  have l := lostEntry p e;have r := lostEntry p f
  have a := b _ (ordinary p D)
  have f0 (r g) (o : D (block r)) (z : ¬Lens.live F r g) : ¬fee F D seeAt r g := by
    simp [fee,o,activeView,z]
  exact ⟨j,k,⟨oi,oj,e.1,e.2.1,f.1,f.2.1,n,l,r,fun _ _ o m u z =>
    twoOnly (P:=fee F D seeAt) a e.1 e.2.1 (f0 _ _ oi l) f.1 f.2.1 (f0 _ _ oj r)
      n m u (f0 _ _ o z)⟩,f⟩

theorem stageDisjoint (p : Valid F) (m : g ∈ F) (u : i ∈ usesAt F g)
    (l : g.1 ∈ stage F) (r : g.2 ∈ stage F) : g.1 &&& g.2 = 0 := by
  obtain ⟨a,b⟩ := nz p.ok.1 p.fr m
  obtain ⟨y,s,v⟩ := someLane a
  obtain ⟨z,t,w⟩ := someLane b
  have d := (stageInfo p.fr).2.2.1 _ l y s v
  have e := (stageInfo p.fr).2.2.1 _ r z t w
  unfold localTo at d e
  by_cases n : y = z
  · subst z
    exact (nonstage u (keepAll m l r (laneOf s (by unfold val;bv_decide)) p.ok.1 p.fr)).elim
  have q := (show ∀ a ∈ positions, ∀ b ∈ positions, a ≠ b → stripe a &&& stripe b = 0 by
    native_decide) y s z t n
  bv_decide

/-- Even an entry that cancels immediately has a nonstage bit on
one side of its gate. -/
theorem reaches (p : Valid F) (oi : D (block i)) (e : Lens.entry F t i g) :
    ∃ j h, D (block j) ∧ Lens.entry F t j h ∧ (val h).getLsbD t := by
  by_cases v : (val g).getLsbD t
  · exact ⟨i,g,oi,e,v⟩
  obtain ⟨m,u,a,b⟩ := e
  have t1 : g.1.getLsbD t ∧ g.2.getLsbD t := by
    rw [val,BitVec.getLsbD_xor] at v
    have o := b.imp And.right And.right
    cases y : g.1.getLsbD t <;> cases z : g.2.getLsbD t <;> simp [y,z] at v o ⊢
  have no (l : g.1 ∈ stage F) (r : g.2 ∈ stage F) : False := by
    have y := congrArg (fun x : Mask => x.getLsbD t) (stageDisjoint p m u l r)
    simp [t1.1,t1.2] at y
  obtain ⟨s,f⟩ := List.mem_filter.mp u
  obtain ⟨l,r⟩ := p.closed _ m _ s (Bool.and_eq_true_iff.mp f).1
  obtain ⟨w,z⟩ := parents p m
  rcases b with b|b
  · obtain ⟨j,h,e,d,e1,_⟩ := origin p z s a r (no b.1) t1.2
    exact ⟨j,h,e1.symm ▸ oi,e,d⟩
  obtain ⟨j,h,e,d,e1,_⟩ := origin p w s a l (fun v => no v b.1) t1.1
  exact ⟨j,h,e1.symm ▸ oi,e,d⟩

def Imported (F : List Gate) (D : Region) (t : Nat) := ∃ i g, D (block i) ∧ Lens.entry F t i g

theorem both (p : Valid F) (b : Tight F D) (d : Pair F D i h j k)
    (a : Imported F D t) : Lens.entry F t i h ∧ Lens.entry F t j k := by
  obtain ⟨_,_,o,e⟩ := a
  obtain ⟨l,x,ol,f,v⟩ := reaches p o e
  obtain ⟨r,y,orr,g,n⟩ := twice p b ol f v
  have all (s z) (o : D (block s)) (a : Lens.entry F t s z) :
      s = i ∧ z = h ∨ s = j ∧ z = k := by
    simpa only [Prod.mk.injEq] using d.only _ _ o a.1 a.2.1 (lostEntry p a)
  rcases all _ _ ol f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases all _ _ orr g with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (n rfl).elim
  · exact ⟨f,g⟩
  · exact ⟨g,f⟩
  exact (n rfl).elim

end
end MC.Cut.Strip.Flow
