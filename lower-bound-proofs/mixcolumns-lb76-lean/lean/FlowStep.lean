import FlowChain
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

def UniqueUse (F : List Gate) (D : Region) (t : Nat) (h k : Gate) :=
  ∀ i g, D (block i) → g ∈ F → i ∈ usesAt F g → awayAt i t → Child h g → g = k

theorem forceUnique (p : Valid F) (b : Tight F D) (q : Sole F D t h)
    (o : D (block i)) (o2 : D (block j)) (e : Lens.entry F t i h) (w : k ∈ F) (u : j ∈ usesAt F k)
    (a : awayAt j t) (d : Child h k) : UniqueUse F D t h k := by
  let P := fee F D (pivotInk F t h)
  have m : Lens.saving F P ≤ 2 := b _ (pivotLegal p q)
  have x : ¬P i h := by
    simp [P,fee,o,active,tax,pivotZero q (nonstage e.2.1) e.2.2.1]
  have y (r g) (a : D (block r)) (s : awayAt r t) (l : Child h g) : ¬P r g := by
    have z := pivotZero q (nonstage e.2.1) s
    rcases l with l|l <;> rw [l] at z <;> simp [P,fee,a,active,tax,z]
  intro r g o3 n z s l
  have ne : h ≠ k := fun eq => irreflexive p w (eq ▸ d)
  rcases twoOnly m e.1 e.2.1 x w u (y j k o2 a d) ne n z (y r g o3 s l) with f|f
  · have eq : g = h := congrArg Prod.snd f
    exact (irreflexive p e.1 (eq ▸ l)).elim
  exact congrArg Prod.snd f

/-- Once the unique importer has only one consumer, every other
nonstage value carrying this bit depends on that consumer. -/
theorem through {I : Word} (p : Valid F) (q : Sole F D t h) (d : UniqueUse F D t h k)
    (oi : D (block i)) (closedI : Sealed I F) (s : i ∈ positions) (a : awayAt i t) (w : x ∈ wires F)
    (u : usedAt F i x) (n : x ∉ stage F) (b : x.getLsbD t) (m : x ∈ I) :
    x = val h ∨ val k ∈ I := by
  let P := fun x : Mask => usedAt F i x → x ∉ stage F → x.getLsbD t →
    x ∈ I → x = val h ∨ val k ∈ I
  suffices P x from this u n b m
  apply ancestors (P:=P) p.ok.1 _ _ w
  · exact fun _ y _ _ z => (z ((stageInfo p.fr).1 y)).elim
  intro g mg l r ug ng bg o
  obtain ⟨l1,r1⟩ := p.closed g mg _ s ug
  obtain ⟨l2,r2⟩ := closedI _ mg o
  have c := charged s ug ng
  have aux (e : Child h g) : val k ∈ I := (d _ g (movedIn oi) mg c (moved a) e) ▸ o
  have orB : g.1.getLsbD t ∨ g.2.getLsbD t := by
    rw [val,BitVec.getLsbD_xor] at bg
    cases f : g.1.getLsbD t <;> cases y : g.2.getLsbD t <;> simp [f,y] at bg ⊢
  rcases orB with y|y
  · by_cases j : g.1 ∈ stage F
    · exact .inl (congrArg val (q.only _ _ (movedIn oi) ⟨mg,c,moved a,.inl ⟨j,y⟩⟩))
    exact .inr ((l l1 j y l2).elim (fun z => aux (.inl z.symm)) id)
  by_cases j : g.2 ∈ stage F
  · exact .inl (congrArg val (q.only _ _ (movedIn oi) ⟨mg,c,moved a,.inr ⟨j,y⟩⟩))
  exact .inr ((r r1 j y r2).elim (fun z => aux (.inr z.symm)) id)

theorem follows (p : Valid F) (q : Sole F D t h) (d : UniqueUse F D t h k)
    (oj : D (block j)) (m : k ∈ F) (u : j ∈ usesAt F k) (a : awayAt j t) (l : Child h k) :
    (val k).getLsbD t := by
  obtain ⟨I,f,w,z,n⟩ := before p m
  obtain ⟨s,y⟩ := List.mem_filter.mp u
  obtain ⟨l1,r1⟩ := p.closed k m _ s (Bool.and_eq_true_iff.mp y).1
  obtain ⟨l2,r2⟩ := parents p m
  have ne : k ≠ h := by intro e;subst h;exact irreflexive p m l
  have e1 (b : k.1.getLsbD t) : k.1 = val h := by
    have j : k.1 ∉ stage F := fun v => ne (q.only _ _ oj ⟨m,u,a,.inl ⟨v,b⟩⟩)
    exact (through p q d oj f s a l2 l1 j b w).resolve_right n
  have e2 (b : k.2.getLsbD t) : k.2 = val h := by
    have j : k.2 ∉ stage F := fun v => ne (q.only _ _ oj ⟨m,u,a,.inr ⟨v,b⟩⟩)
    exact (through p q d oj f s a r2 r1 j b z).resolve_right n
  have diff : k.1 ≠ k.2 := fun e => nonzero p u (by simp [val,e])
  rw [val,BitVec.getLsbD_xor]
  rcases l with l|l
  · have y : k.2.getLsbD t = false := Bool.eq_false_iff.mpr fun b => diff (l.symm.trans (e2 b).symm)
    rw [←l,q.active,y];rfl
  have y : k.1.getLsbD t = false := Bool.eq_false_iff.mpr fun b => diff ((e1 b).trans l)
  rw [←l,q.active,y];rfl

end
end MC.Cut.Strip.Flow
