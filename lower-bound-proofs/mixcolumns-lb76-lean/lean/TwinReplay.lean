import TwinLow
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
variable {pr : Prop} {H : List MC.Side.Val}

def Ready (F : List Gate) (i j t : Nat) (a : Nib) (H : List MC.Side.Val) :=
  District F i j ∧ ¬Forked F i ∧
    ∀ g ∈ ends F i j, top j t a (val g) = 0 ∨ look i j t a (val g) ∈ H

theorem run (p : Valid F) (ij : Triple.Pair i j) (b : Bridge.Uniform F j i Y)
    (e : pr → Ready F i j t a H)
    (m : x ∈ wires F) (s : uses F i x) (guard : pr → ¬frontier F i j x) :
    Reach (list F i j t a pr ++ H) (look i j t a x) := by
  suffices h : uses F i x → (pr → ¬frontier F i j x) →
      Reach (list F i j t a pr ++ H) (look i j t a x) from h s guard
  apply ancestors (P:=fun x => uses F i x → (pr → ¬frontier F i j x) →
      Reach (list F i j t a pr ++ H) (look i j t a x)) p.ok.1 _ _ m
  · intro y u _ _ _
    exact .base (input ij u)
  intro g mg l r u n
  have h : val g ∈ wires F := tailVal (List.mem_map_of_mem mg)
  by_cases bad : frontier F i j (val g) ∧ top j t a (val g) = 0
  · exact lowRun p ij b h bad.1 (.inl bad.2)
  have step (x) (w : x ∈ wires F) (v : uses F i x) (s : x = g.1 ∨ x = g.2)
      (ind : uses F i x → (pr → ¬frontier F i j x) →
        Reach (list F i j t a pr ++ H) (look i j t a x)) :
      Reach (list F i j t a pr ++ H) (look i j t a x) := by
    by_cases d : pr ∧ frontier F i j x
    · obtain ⟨q,nf,f⟩ := e d.1
      obtain ⟨k,y,rfl⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right
        fun a => d.2.2.2.1 ((stageInfo p.fr).1 a))
      exact lowRun p ij b w d.2 (f k (last ij q nf y d.2 mg u s (n d.1)))
    exact ind v (fun z y => d ⟨z,y⟩)
  have y := Flow.parents p mg
  have z := Core.follow mg u
  exact allow ij mg (.inl u) (fun f => ⟨fun k => bad ⟨f,k⟩,fun k => n k f⟩)
    (step _ y.1 z.1 (.inl rfl) l) (step _ y.2 z.2 (.inr rfl) r)

theorem five (p : Valid F) (ij : Triple.Pair i j) (b : Bridge.Uniform F j i Y)
    (e : pr → Ready F i j t a H) :
    5 ≤ (F.filter (bill F i j t a pr)).length + H.length := by
  have need : MC.Side.targets ⊆ (primary (col i) ++ primary (col (i+1))).map (face i) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  have all (u) (m : u ∈ MC.Side.targets) : Reach (list F i j t a pr ++ H) u := by
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp (need m)
    have d : (primary (col i) ++ primary (col (i+1))).all (fun z => decide (z &&& stripe j = 0)) := by
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    rw [←plain (t:=t) (a:=a) (of_decide_eq_true (List.all_eq_true.mp d x y))]
    have facts : x ∈ wires F ∧ uses F i x := by
      rcases List.mem_append.mp y with a|a
      · have h : i ∈ positions := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
        exact ⟨p.ok.2 _ (RankEdit.over _ h a),i,h,by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide,x,a,.here⟩
      have h : i+1 ∈ positions := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
      exact ⟨p.ok.2 _ (RankEdit.over _ h a),i+1,h,by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide,x,a,.here⟩
    apply run p ij b e facts.1 facts.2
    intro _ v; apply v.2.2.2
    have := of_decide_eq_true (List.all_eq_true.mp d x y)
    unfold erase;bv_decide
  have := MC.Side.lower _ all
  simpa [list] using this
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
