import RippleFour
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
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
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

theorem singleBlock (p : Valid F) (w : F.length ≤ 77) (f : affected F = [r]) :
    (r = 0 ∨ r = 3) ∧ 3 ≤ (arrivals F r).length := by
  refine ⟨pairedOnly p f w,?_⟩
  obtain ⟨a,m,d,t,n,_⟩ := (escape p w).2.2.2.2 _ f
  have ne : a ≠ d := fun k => n (k ▸ rfl)
  have l := subLen (show [a,d].Nodup by simp [ne]) (show [a,d] ⊆ arrivals F r by simp [m,t])
  change 2 ≤ (arrivals F r).length at l
  match e : arrivals F r with
  | [] => simp [e] at l
  | [_] => simp [e] at l
  | [a,d] => have := allPairs p f e;omega
  | _::_::_::_ => simp

def Focus92 (F : List Gate) :=
  ∃ r, affected F = [r] ∧ (r = 0 ∨ r = 3) ∧
    (((arrivals F r).length = 3 ∧ Triangle F r) ∨
      ∃ a d z o, arrivals F r = [a,d,z,o] ∧
        (∀ k ∈ arrivals F r, signal F k ∈ stage F) ∧
        signal F a ^^^ signal F d ^^^ signal F z ^^^ signal F o = 0 ∧
        (Uniform77 F r a d z o ∨ TwoPairs F r a d z o))

theorem edgeCases (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ (SplitCase F ∨ Focus92 F) := by
  obtain ⟨u,k⟩ := frontier92 p l v
  refine ⟨u,k.imp_right ?_⟩
  rintro ⟨r,f,_,h,_,t,_⟩
  obtain ⟨b,y⟩ := singleBlock p l f
  refine ⟨r,f,b,?_⟩
  match e : arrivals F r with
  | [] => simp [e] at y
  | [_] => simp [e] at y
  | [_,_] => simp [e] at y
  | [a,d,z] => exact .inl ⟨by simp,triangle92 p f v e (t _ _ _ e)⟩
  | [a,d,z,o] => exact .inr ⟨a,d,z,o,rfl,by simpa only [e] using four92 p v f l e⟩
  | _::_::_::_::_::_ => simp [e] at h

/-- Obligations on a shortest counterexample of any depth. -/
structure Survivor (F : List Gate) : Prop where
  base : Portals.Remaining F
  route : 88 + (blocks.map (toll F)).sum ≤ routedCost F
  shortage : ∃ r ∈ affected F, Shortage F r ∧ toll F r < frequency F r
  edit : ∃ ρ, Edit F ρ ∧
    ∀ B : Nat → Nat, (∀ i ∈ positions, Patch F ρ i (B i)) →
      88 + savings F ρ ≤ F.length + (positions.map B).sum
  shape : F.length ≤ 77 → ∀ r, affected F = [r] → (r = 0 ∨ r = 3) ∧ 3 ≤ (arrivals F r).length
  edge : F.length ≤ 77 → routedCost F ≤ 92 →
      routedCost F = 92 ∧ (SplitCase F ∨ Focus92 F)

theorem reduction88 (h : Computes G) (v : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Survivor F := by
  obtain ⟨F,m,c⟩ := Portals.completeReduction h v
  have p := c.base.old.old.1.old.old.valid
  obtain ⟨ρ,e⟩ := editExists p
  exact ⟨F,m,c,Ripple.global p,Ripple.deficit p (by omega),
    ⟨_,e,fun _ => e.price p⟩,fun l _ => singleBlock p l,edgeCases p⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Survivor F := by
  constructor
  · rintro h ⟨F,a⟩
    exact Portals.goal.mp h ⟨F,a.base⟩
  intro n;refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,a⟩ := reduction88 h (by omega)
  exact n ⟨F,a⟩

end
end MC.Cut.Strip.Ripple
