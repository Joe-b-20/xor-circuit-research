import CompileBlock
import CombineRuns
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
/-- Reach is traced back through all operands, including cancellations. -/
def reaches (F : List Gate) (B : Nat → Bool) (x : Mask) :=
  ∃ i ∈ positions, B (block i) ∧ path F i x
def wanted (F : List Gate) (B : Nat → Bool) (g : Gate) :=
  decide (val g ∈ stage F ∨ reaches F B (val g))
def outside (F : List Gate) (B : Nat → Bool) := F.filter (wanted F (fun r => !B r))
def alone (F : List Gate) (B : Nat → Bool) := F.length - (outside F B).length
def sees (F : List Gate) (r : Nat) (g : Gate) :=
  decide (val g ∉ stage F ∧ reaches F (fun i => i == r) (val g))
def cone (F : List Gate) (r : Nat) := F.filter (sees F r)
def volume (F : List Gate) := (blocks.map fun r => (cone F r).length).sum

def Offer (F : List Gate) (r : Nat) (L : List Gate) :=
  containsAll (0 :: stage F) L ∧
    ∀ i ∈ positions, block i = r → primary (col i) ⊆ L.map val ++ (0 :: stage F)

structure Least (F : List Gate) : Prop where
  valid : Valid F
  shortest : ∀ G, Computes G → F.length ≤ G.length
  narrow : ∀ G, Valid G → G.length = F.length → volume F ≤ volume G

theorem smallest {α : Type} (P : α → Prop) (f : α → Nat) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ x, P x → f b ≤ f x := by
  suffices ∀ n, ∀ a, P a → f a = n → ∃ b, P b ∧ ∀ x, P x → f b ≤ f x from this _ a ha rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y py e
    by_cases z : ∃ t, P t ∧ f t < n
    · obtain ⟨t,h,w⟩ := z
      exact ih _ w t h rfl
    exact ⟨y,py,fun x px => e ▸ Nat.le_of_not_gt (fun v => z ⟨x,px,v⟩)⟩

theorem minimum (h : Computes G) : ∃ F, Least F ∧ F.length ≤ G.length := by
  obtain ⟨H,w,t⟩ := smallest Computes List.length G h
  obtain ⟨K,a,b,d,s⟩ := MC.Sharing.prune w.1
  have ok : Valid K := ⟨⟨a,fun x m => (s x).mpr (w.2 x m)⟩,b⟩
  obtain ⟨F,⟨p,n⟩,l⟩ := smallest (fun K => Valid K ∧ K.length = H.length) volume K
    ⟨ok, Nat.le_antisymm d (t K ok.ok)⟩
  exact ⟨F,⟨p,fun L u => n ▸ t L u,fun L u v => l L ⟨u,v.trans n⟩⟩,n ▸ t G h⟩

theorem subRun (I : Word) (D : Mask → Prop) [DecidablePred D] (init : inputs ⊆ I)
    (step : ∀ g ∈ F, D (val g) → (D g.1 ∨ g.1 ∈ I) ∧ (D g.2 ∨ g.2 ∈ I))
    (s : H ⊆ F) (w : wellFormed H) :
    containsAll I (H.filter (fun g => decide (D (val g)))) ∧
    ∀ x ∈ wires H, D x → x ∈ (H.filter (fun g => decide (D (val g)))).map val ++ I := by
  induction H with
  | nil => exact ⟨trivial,fun _ m _ => init m⟩
  | cons g H ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp s
    obtain ⟨⟨u,v⟩,a⟩ := wf_cons.mp w
    obtain ⟨b,c⟩ := ih t a
    rw [List.filter_cons]
    by_cases q : D (val g)
    · rw [if_pos (decide_eq_true q)]
      obtain ⟨x,y⟩ := step g m q
      refine ⟨⟨x.elim (c _ u) (fun h => List.mem_append.mpr (.inr h)),
        y.elim (c _ v) (fun h => List.mem_append.mpr (.inr h)),b⟩,?_⟩
      intro z n l
      rcases List.mem_cons.mp n with rfl|r
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (c _ r l)
    rw [if_neg (fun y => q (of_decide_eq_true y))]
    exact ⟨b,fun z n l => c z ((List.mem_cons.mp n).resolve_left (fun e => q (e ▸ l))) l⟩

theorem follow (m : g ∈ F) (w : reaches F B (val g)) : reaches F B g.1 ∧ reaches F B g.2 := by
  obtain ⟨i,s,d,u⟩ := w
  exact ⟨⟨i,s,d,pathParent m (.inl rfl) u⟩,⟨i,s,d,pathParent m (.inr rfl) u⟩⟩

theorem outsideOK (p : Valid F) (B : Nat → Bool) :
    containsAll (0::inputs) (outside F B) ∧
      0 :: stage F ⊆ (outside F B).map val ++ (0::inputs) ∧
      ∀ i ∈ positions, ¬B (block i) → primary (col i) ⊆ (outside F B).map val ++ (0::inputs) := by
  obtain ⟨a,b⟩ := subRun (F:=F) (0::inputs)
    (fun x => x ∈ stage F ∨ reaches F (fun i => !B i) x)
    (fun _ m => List.mem_cons_of_mem _ m) (by
      intro g m v
      rcases v with y|y
      · have d := (stageInfo p.fr).2.2.2.1 _ m y
        exact ⟨.inl (.inl d.1),.inl (.inl d.2)⟩
      exact ⟨.inl (.inr (follow m y).1),.inl (.inr (follow m y).2)⟩)
    (List.Subset.refl F) p.ok.1
  refine ⟨a,?_,?_⟩
  · intro x m
    rcases List.mem_cons.mp m with rfl|q
    · exact List.mem_append.mpr (.inr List.mem_cons_self)
    exact b _ ((stageInfo p.fr).2.1 q) (.inl q)
  intro i u d x z
  exact b _ (p.ok.2 _ ((Zones.zoneSeeds _ u).2.2 z)) (.inr ⟨i,u,by simp [d],x,z,.here⟩)

theorem coneOK (p : Valid F) (r : Nat) : Offer F r (cone F r) := by
  obtain ⟨a,b⟩ := subRun (F:=F) (0::stage F)
    (fun x => x ∉ stage F ∧ reaches F (fun i => i == r) x)
    (fun _ m => List.mem_cons_of_mem _ ((stageInfo p.fr).1 m)) (by
      intro g m v
      have pick (x) (hx : reaches F (fun i => i == r) x) :
          (x ∉ stage F ∧ reaches F (fun i => i == r) x) ∨ x ∈ 0 :: stage F := by
        by_cases y : x ∈ stage F
        · exact .inr (List.mem_cons_of_mem _ y)
        exact .inl ⟨y,hx⟩
      exact ⟨pick _ (follow m v.2).1,pick _ (follow m v.2).2⟩)
    (List.Subset.refl F) p.ok.1
  refine ⟨a,?_⟩
  intro i s e x m
  by_cases n : x ∈ stage F
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ n))
  exact b x (p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) ⟨n,i,s,beq_iff_eq.mpr e,x,m,.here⟩
end
end MC.Cut.Strip.Fold.Triad.Core
