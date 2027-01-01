import UnitTwelve
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
open MC.Bipolar (distinctKeys scored lowTargets)

def freeSet (F : List Gate) (i j : Nat) := MC.Side.base ++ MC.Side.targets ++ P F i j

theorem pureSet (p : Valid F) (s : Triple.Pair i j)
    (r : x ∈ wires F) (k : nib j x = 0) :
    face i x ∈ freeSet F i j := by
  by_cases d : face i x ∈ MC.Side.base ++ MC.Side.targets
  · exact List.mem_append.mpr (.inl d)
  rcases liveSource p s r with b | ⟨g,h,t,o,q⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl b)))
  have pg : pureHelper i j g := by
    unfold pureHelper aux
    rw [o,q,k,t]
    simp [d]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,pg⟩,o⟩))

theorem freeCancel {t x y : MC.Side.Val}
    (d : ∀ h ∈ P F i j, t ^^^ h ∉ freeSet F i j)
    (a : x ∈ freeSet F i j) (b : y ∈ freeSet F i j) (e : x ^^^ y = t) :
    x ∈ MC.Side.base ++ MC.Side.targets ∧ y ∈ MC.Side.base ++ MC.Side.targets := by
  constructor
  · exact (List.mem_append.mp a).resolve_right (fun m => d _ m (by rw [←e];rwa [show x ^^^ y ^^^ x = y by bv_decide]))
  exact (List.mem_append.mp b).resolve_right (fun m => d _ m (by rw [←e];rwa [show x ^^^ y ^^^ y = x by bv_decide]))

theorem rawGoal (p : Valid F) (s : Triple.Pair i j) (t : MC.Side.Val) (mt : t ∈ MC.Side.targets)
    (d : ∀ h ∈ P F i j, t ^^^ h ∉ freeSet F i j) :
    scored (sideLow i) (sideLow j) (M F i j) (t.extractLsb' 0 4) := by
  have need : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨x,m,v⟩ := List.mem_map.mp (need mt)
  obtain ⟨mx,z⟩ := List.mem_filter.mp m
  let D := scored (sideLow i) (sideLow j) (M F i j) (t.extractLsb' 0 4)
  have nz := (show ∀ t ∈ MC.Side.targets, t.extractLsb' 0 4 ≠ 0 by native_decide) _ mt
  suffices h : nib j x = 0 → face i x = t → D from h (beq_iff_eq.mp z) v
  apply ancestors (P:=fun x => nib j x = 0 → face i x = t → D) p.ok.1 _ _ (p.ok.2 _ mx)
  · intro y u _ _ k
    have b := faceInputs (i:=i) (s.imp And.left And.left) (List.mem_map.mpr ⟨y,u,k⟩)
    exact ((show ∀ t ∈ MC.Side.targets, t ∉ MC.Side.base by native_decide) _ mt b).elim
  intro g mg l r z e
  obtain ⟨ma,mb⟩ := Flow.parents p mg
  have same : nib j g.1 = nib j g.2 := by unfold val at z;rw [nibXor] at z;bv_decide
  rw [faceVal] at e
  by_cases k : nib j g.1 = 0
  · have b := same.symm.trans k
    obtain ⟨u,v⟩ := freeCancel d (pureSet p s ma k) (pureSet p s mb b) e
    rcases MC.Side.OneCost.independent _ u _ v (e.symm ▸ mt) with h|h
    · apply r b;unfold face at e h ⊢;bv_decide
    apply l k;unfold face at e h ⊢;bv_decide
  have q := transitions p s ma mb k same
  unfold face at e
  have eq : nib i g.1 ^^^ nib i g.2 = t.extractLsb' 0 4 := by bv_decide
  rw [eq] at q
  exact q.resolve_right (by bv_decide)

theorem openUnit (p : Valid F) (s : Triple.Pair i j) 
    (u : Nib) (mu : u ∈ unitNibs)
    (d : ∀ h ∈ P F i j, ((0 : Nib) ++ u) ^^^ h ∉ freeSet F i j) :
    scored (sideLow i) (sideLow j) (M F i j) u := by
  apply Classical.byContradiction
  intro no
  have one : u ≠ 0 := of_decide_eq_true (List.all_eq_true.mp
    (show unitNibs.all (fun v => decide (v ≠ 0)) by native_decide) _ mu)
  have inv (x : Mask) (m : x ∈ wires F) : quietUnit u i j x := by
    apply ancestors (P:=quietUnit u i j) p.ok.1 _ _ m
    · intro z v _
      have tab : unitNibs.all (fun u => inputs.all fun z => decide
          (nib i z &&& u = 0 ∨ (nib j z = 0 ∧ nib i z = u ∧ nib 7 z = 0))) := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
      unfold quietUnit
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab u mu) z v)
    intro g mg l r
    have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
    have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
    have hv : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor _ _ _
    obtain ⟨ma,mb⟩ := Flow.parents p mg
    have mc : val g ∈ wires F := tailVal (List.mem_map_of_mem mg)
    by_cases z : nib i (val g) &&& u = 0
    · exact .inl z
    by_cases q : nib j (val g) = 0
    · unfold quietUnit at l r ⊢
      have f : nib j g.1 = 0 ∧ nib j g.2 = 0 := by bv_decide
      have ta := pureSet p s ma f.1
      have tb := pureSet p s mb f.2
      have tc := pureSet p s mc q
      rw [faceVal] at tc
      have aux (x y : MC.Side.Val) (_a : x ∈ freeSet F i j) (b : y ∈ freeSet F i j)
          (c : x ^^^ y ∈ freeSet F i j) (e : x = (0 : Nib) ++ u) :
          (x ^^^ y).extractLsb' 0 4 &&& u = 0 ∨ x ^^^ y = (0 : Nib) ++ u := by
        obtain ⟨v,w⟩ := freeCancel d b c (by bv_decide)
        rcases List.mem_append.mp w with hb|ht
        · have tr : ∀ u ∈ unitNibs, ∀ v ∈ MC.Side.base, v.extractLsb' 0 4 &&& u = 0 ∨
              v = (0 : Nib) ++ u := by native_decide
          exact tr u mu _ hb
        have hx : x ∈ MC.Side.base := by
          rw [e];exact (show ∀ u ∈ unitNibs, (0 : Nib) ++ u ∈ MC.Side.base by native_decide) _ mu
        rcases MC.Side.OneCost.independent _ (List.mem_append.mpr (.inl hx)) _ v ht with h|h <;> bv_decide
      have l' := aux _ _ ta tb tc
      have r' := aux _ _ tb ta (by rw [BitVec.xor_comm];exact tc)
      unfold face at l' r'
      bv_decide
    unfold quietUnit at l r
    have e (x : Mask) (mx : x ∈ wires F) (n : nib j x = nib j (val g))
        (k : nib i x ^^^ nib i (val g) = u) : False := by
      have v := transitions p s mx mc (n.symm ▸ q) n
      rw [k] at v
      have := v.resolve_left no
      bv_decide
    have vl : nib j g.1 = 0 ∧ nib i g.1 = u ∨ nib j g.2 = 0 ∧ nib i g.2 = u := by bv_decide
    rcases vl with vl|vl
    · exact (e _ mb (by bv_decide) (by bv_decide)).elim
    exact (e _ ma (by bv_decide) (by bv_decide)).elim
  have tab : unitNibs.all (fun w => outputs.any (fun x =>
      decide (nib i x &&& w ≠ 0 ∧ nib 7 x ≠ 0))) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨x,m,q⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab u mu)
  obtain ⟨h,k⟩ := of_decide_eq_true q
  have v := inv x (p.ok.2 x m)
  unfold quietUnit at v
  exact k (v.resolve_left h).2.2
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
