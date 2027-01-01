import HarborLocal
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}

/-- Suppression is decided for an operand of a particular gate.
Stage operands can still be read unchanged at other gates. -/
def omitArm (F : List Gate) (g : Gate) (x : Mask) : Prop :=
  x ∈ stage F ∧ ¬Fits F (val g) x

def arm (F : List Gate) (ρ : Mask → Mask) (g : Gate) (x : Mask) :=
  if omitArm F g x then 0 else ρ x

def join (F : List Gate) (ρ : Mask → Mask) (g : Gate) :=
  arm F ρ g g.1 ^^^ arm F ρ g g.2

structure Edit (F : List Gate) (ρ : Mask → Mask) : Prop where
  stable : ∀ x ∈ stage F, ρ x = x
  rule : ∀ g ∈ F, val g ∉ stage F → ρ (val g) = join F ρ g

theorem editExists (p : Valid F) : ∃ ρ, Edit F ρ := by
  suffices ∀ G : List Gate, Fresh G → wellFormed G →
      ∃ ρ : Mask → Mask, (∀ x ∈ stage F, ρ x = x) ∧
        ∀ g ∈ G, val g ∉ stage F → ρ (val g) = join F ρ g by
    obtain ⟨ρ,k,h⟩ := this _ p.fr p.ok.1
    exact ⟨ρ,k,h⟩
  intro G
  induction G with
  | nil => exact fun _ _ => ⟨id,fun _ _ => rfl,by simp⟩
  | cons g G ih =>
    intro fr w
    obtain ⟨⟨a,b⟩,wf⟩ := wf_cons.mp w
    obtain ⟨ρ,k,h⟩ := ih fr.2 wf
    by_cases n : val g ∈ stage F
    · refine ⟨ρ,k,?_⟩
      intro t m u;rcases List.mem_cons.mp m with rfl|m
      · exact (u n).elim
      exact h _ m u
    let τ := fun x => if x = val g then join F ρ g else ρ x
    have e (x) (m : x ∈ wires G) : τ x = ρ x := if_neg (fun (l : x = val g) => fr.1 (l ▸ m))
    have j (t : Gate) (l : t.1 ∈ wires G) (r : t.2 ∈ wires G) : join F τ t = join F ρ t := by
      simp only [join,arm,e _ l,e _ r]
    refine ⟨τ,fun x m => (if_neg (fun (u : x = val g) => n (u ▸ m)) : τ x = ρ x).trans (k _ m),?_⟩
    intro t m u
    rcases List.mem_cons.mp m with rfl|m
    · rw [j _ a b];exact if_pos rfl
    rw [e _ (tailVal (List.mem_map_of_mem m)),h _ m u,j _ (allWires wf m (by simp [eqn]))
      (allWires wf m (by simp [eqn]))]

theorem Edit.unique (p : Valid F) {τ} (a : Edit F ρ) (b : Edit F τ)
    (m : x ∈ wires F) : ρ x = τ x := by
  apply ancestors (P:=fun x => ρ x = τ x) p.ok.1 _ _ m
  · intro y w _
    have s := (stageInfo p.fr).1 w;rw [a.stable _ s,b.stable _ s]
  intro g w l h
  by_cases n : val g ∈ stage F
  · rw [a.stable _ n,b.stable _ n]
  simp only [a.rule _ w n,b.rule _ w n,join,arm,l,h]

theorem Edit.fits (p : Valid F) (e : Edit F ρ) (w : x ∈ wires F)
    (n : x ∉ stage F) : Fits F x (ρ x) := by
  let P := fun x => x ∉ stage F → Fits F x (ρ x)
  suffices P x from this n
  apply ancestors (P:=P) p.ok.1 _ _ w
  · exact fun y m _ b => (b ((stageInfo p.fr).1 m)).elim
  intro g m l h o i s u
  obtain ⟨a,b⟩ := p.closed _ m _ s u
  have f (x) (d : P x) (v : usedAt F i x) : seeAt i (arm F ρ g x) = arm F ρ g x := by
    unfold arm;split
    · simp [seeAt]
    next q =>
      by_cases z : x ∈ stage F
      · rw [e.stable _ z];exact (Classical.byContradiction (fun k => q ⟨z,k⟩) :
          Fits F (val g) x) _ s u
      exact d z _ s v
  have l1 := f _ l a;have l2 := f _ h b
  rw [e.rule g m o,join];unfold seeAt at l1 l2 ⊢;bv_decide

def freeEdit (F : List Gate) (ρ : Mask → Mask) (g : Gate) : Prop :=
  ρ (val g) = 0 ∨ ρ (val g) ∈ stage F ∨ arm F ρ g g.1 = 0 ∨ arm F ρ g g.2 = 0 ∨
    ¬∃ i ∈ positions, usedAt F i (val g)

def removed (F : List Gate) (ρ : Mask → Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ freeEdit F ρ g)

def savings (F : List Gate) (ρ : Mask → Mask) := (F.filter (removed F ρ)).length

end
end MC.Cut.Strip.Harbor
