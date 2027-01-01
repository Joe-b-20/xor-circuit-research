import SourceSpan
import SharedSource
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

structure Window (B : Nat → Bool) (M : Mask) : Prop where
  stripes : ∀ i ∈ positions, stripe i &&& M = 0 ∨ stripe i &&& M = stripe i
  outputs : ∀ x, target B x → x &&& M = x

theorem stageProject (p : Valid F) (w : Window B M) (a : x ∈ 0 :: stage F) :
    x &&& M = 0 ∨ x &&& M = x := by
  rcases List.mem_cons.mp a with rfl|m
  · simp
  by_cases z : x = 0
  · simp [z]
  obtain ⟨i,s,h⟩ := Lens.someLane z
  have u := (stageInfo p.fr).2.2.1 x m i s h
  unfold localTo at u
  rcases w.stripes i s with t|t
  · left;bv_decide
  right;bv_decide

theorem oneProjects (p : Least F) (w : Window B M)
    (cap : (F.filter (across F whole B)).length ≤ 1) :
    ∀ x, port F B x → x &&& M ∈ free F B := by
  have a := (outsideOK p.valid B).2.1
  have z : (0 : Mask) ∈ free F B := a List.mem_cons_self
  intro x m
  by_cases u : x ∈ 0 :: stage F
  · rcases stageProject p.valid w u with v|v <;> rw [v]
    · exact z
    exact m.1
  obtain ⟨g,t,rfl,k⟩ := sharedSource p B x m.1 m.2 u
  obtain ⟨l,r⟩ := singleAcrossParents p.valid t k cap
  have y := a (List.mem_cons_of_mem (0:Mask) l)
  have q := a (List.mem_cons_of_mem (0:Mask) r)
  rw [show val g &&& M = (g.1 &&& M) ^^^ (g.2 &&& M) by unfold val;bv_decide]
  rcases stageProject p.valid w (List.mem_cons_of_mem (0:Mask) l) with v|v <;>
    rcases stageProject p.valid w (List.mem_cons_of_mem (0:Mask) r) with d|d <;> rw [v,d]
  · simpa using z
  · simpa [free] using q
  · simpa [free] using y
  exact m.1

/-- A unique source outside the target window would be independent.
    Thus every such source needs at least one other. -/
theorem otherPort (p : Minimum F) (w : Window B M) (m : port F B x)
    (bad : x &&& M ≠ x) : ∃ y, port F B y ∧ y ≠ x ∧ y &&& M ≠ y := by
  apply Classical.byContradiction;intro n
  exact bad (sourceClosed (V:=fun x => x &&& M = x) (by simp)
    (by intro a b s t;bv_decide) p m
    (fun y e u => Classical.byContradiction fun f => n ⟨y,e,u,f⟩) w.outputs)

theorem oneLocal (p : Least F) (w : Window B M)
    (cap : (F.filter (across F whole B)).length ≤ 1) (m : port F B x) : x &&& M = x := by
  have q : Minimum F := ⟨p.valid.ok,p.shortest⟩
  have no (y) (n : port F B y) (b : y &&& M ≠ y) : y ∉ 0 :: stage F := by
    intro z
    exact survive q B (fun x => x &&& M) (oneProjects p w cap) w.outputs
      (by intro g _;unfold val;bv_decide) n ((stageProject p.valid w z).resolve_right b)
  apply Classical.byContradiction; intro e
  obtain ⟨y,h,ne,t⟩ := otherPort q w m e
  obtain ⟨g,o,u,a⟩ := sharedSource p B x m.1 m.2 (no x m e)
  obtain ⟨j,k,v,d⟩ := sharedSource p B y h.1 h.2 (no y h t)
  have diff : j ≠ g := by intro f;subst j;exact ne (v.symm.trans u)
  have b : 2 ≤ (F.filter (across F whole B)).length :=
    subLen (xs:=[j,g]) (by simp [diff]) (by
      intro i h;simp at h;rcases h with rfl|rfl
      · exact List.mem_filter.mpr ⟨k,d⟩
      exact List.mem_filter.mpr ⟨o,a⟩)
  omega

theorem oneInternal (p : Least F) (w : Window B M)
    (cap : (F.filter (across F whole B)).length ≤ 1) (m : g ∈ remnant F B) :
    g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 ∧ val g &&& M = val g := by
  have q : Minimum F := ⟨p.valid.ok,p.shortest⟩
  have h := propagate (D:=fun x => x &&& M = x) q B (fun _ => oneLocal p w cap)
    (by intro a b s t;bv_decide) g m
  exact ⟨h.1,h.2,by unfold val;bv_decide⟩
#print axioms oneInternal
end
end MC.Cut.Strip.Fold.Triad.Core
