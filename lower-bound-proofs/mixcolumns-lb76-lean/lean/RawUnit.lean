import Charge32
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
def unitNibs : List Nib := [1,2,4,8]
def sideLow (i : Nat) (g : Gate) := nib i (val g)

theorem pureFace (p : Valid F) (s : Triple.Pair i j) (a : (P F i j).length = 0)
    (r : x ∈ wires F) (k : nib j x = 0) :
    face i x ∈ MC.Side.base ++ MC.Side.targets := by
  by_cases d : face i x ∈ MC.Side.base ++ MC.Side.targets
  · exact d
  rcases liveSource p s r with b | ⟨g,h,t,o,q⟩
  · exact List.mem_append.mpr (.inl b)
  have pg : pureHelper i j g := by
    unfold pureHelper aux
    rw [o,q,k,t]
    simp [d]
  have m' : face i (val g) ∈ P F i j :=
    List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,pg⟩,rfl⟩
  have := List.length_pos_of_mem m'
  omega

theorem transitions (p : Valid F) (s : Triple.Pair i j) (mx : x ∈ wires F)
    (my : y ∈ wires F) (b : nib j x ≠ 0) (c : nib j x = nib j y) :
    scored (sideLow i) (sideLow j) (M F i j) (nib i x ^^^ nib i y) ∨ nib i x = nib i y := by
  by_cases a : nib i x = 0
  · by_cases d : nib i y = 0
    · right;exact a.trans d.symm
    obtain ⟨g,m,u,_⟩ := lowSource p s my d (c ▸ b)
    exact .inl (.inl ⟨g,m,by unfold sideLow;bv_decide⟩)
  obtain ⟨g,m,u,v,_⟩ := lowSource p s mx a b
  by_cases d : nib i y = 0
  · exact .inl (.inl ⟨g,m,by unfold sideLow;bv_decide⟩)
  obtain ⟨h,n,w,r,_⟩ := lowSource p s my d (c ▸ b)
  exact .inl (.inr ⟨g,m,h,n,v.trans (c.trans r.symm),by rw [sideLow,sideLow,u,w]⟩)

def quietUnit (u : Nib) (i j : Nat) (x : Mask) :=
  nib i x &&& u = 0 ∨ (nib j x = 0 ∧ nib i x = u ∧ nib 7 x = 0)

theorem rawUnit (p : Valid F) (s : Triple.Pair i j) (a : (P F i j).length = 0)
    (u : Nib) (mu : u ∈ unitNibs) :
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
      have ta := pureFace p s a ma f.1
      have tb := pureFace p s a mb f.2
      have tc := pureFace p s a mc q
      rw [faceVal] at tc
      rcases List.mem_append.mp tc with hb|ht
      · have tr : ∀ u ∈ unitNibs, ∀ v ∈ MC.Side.base, v.extractLsb' 0 4 &&& u = 0 ∨
            v = (0 : Nib) ++ u := by native_decide
        have k := tr _ mu _ hb
        unfold face at k
        bv_decide
      rcases MC.Side.OneCost.independent _ ta _ tb ht with h|h <;>
        unfold face at h <;> bv_decide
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
