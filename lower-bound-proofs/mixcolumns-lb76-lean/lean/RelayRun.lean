import RelayStep
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
theorem relayRun (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (e : Aligned F ρ) (k : Border F ρ P)
    (b : Build H P) (l : Images F P ρ) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build H Q ∧ top P ⊆ top Q ∧ Images F Q ρ ∧ Border F ρ Q ∧ (∀ x ∈ wires G, Held F ρ Q x) ∧
    Bundle.totalCost Q + (G.filter (freeMap F ρ)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ Bundle.totalCost P + G.length := by
  induction G with
  | nil =>
    exact ⟨P,b,List.Subset.refl _,l,k,fun _ m => heldTop b (l _ ((stageInfo p.fr).1 m)),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,inc,L,cut,h,d⟩ := ih o sb
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬freeMap F ρ g := by simp [freeMap,n]
      have k : ρ (val g) ∈ top R := L _ n
      refine ⟨R,c,inc,L,cut,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact heldTop c k
        exact h _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,z,k,r⟩ := relayStep p a e c L cut m n (h _ u) (h _ v)
    refine ⟨Q,c1,fun _ w => z.base (inc w),fun _ w => z.base (L _ w),fun _ m n _ u _ x v o y => z.base (cut _ m n _ u _ x v o y),?_,?_⟩
    · intro x j;rcases List.mem_cons.mp j with rfl|j
      · exact k
      exact (h _ j).grow z
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at r ⊢ <;> omega

def Keeps (ρ : Mask → Mask) := ∀ i ∈ positions, ∀ x, seeAt i x = x → seeAt i (ρ x) = ρ x

theorem priceFrom (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (e : Aligned F ρ) (k : Border F ρ P) (b : Build H P) (l : Images F P ρ) (v : Keeps ρ)
    (patch : ∀ Q, Build H Q → top P ⊆ top Q → ∀ i ∈ positions, (∀ x ∈ primary (col i), ρ x ∈ Bundle.stock Q i) →
      Makes (Bundle.stock Q i) i (B i)) :
    88 + (F.filter (freeMap F ρ)).length + kept F ≤ F.length + Bundle.totalCost P +
      (positions.map B).sum := by
  obtain ⟨Q,d,inc,_,_,h,r⟩ := relayRun p a e k b l p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost Q + (F.filter (freeMap F ρ)).length + kept F ≤ _ at r
  have w := d.finishOn (S:=Bundle.stock Q) (B:=B) (fun _ _ => List.Subset.refl _) (by
    intro i s
    apply patch _ d inc i s
    intro x m
    have y := v _ s x (Lens.dest s m)
    have u := h _ (p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m))
    exact y ▸ u.get i ⟨s,selected m,fun _ => y⟩)
  omega

theorem relayPrice (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (e : Aligned F ρ) (k : Border F ρ P) (b : Build F P) (l : Images F P ρ) (v : Keeps ρ)
    (patch : ∀ Q, Build F Q → ∀ i ∈ positions, (∀ x ∈ primary (col i), ρ x ∈ Bundle.stock Q i) →
      Makes (Bundle.stock Q i) i (B i)) :
    88 + (F.filter (freeMap F ρ)).length + kept F ≤ F.length + Bundle.totalCost P +
      (positions.map B).sum :=
  priceFrom p a e k b l v (fun Q d _ => patch Q d)

theorem directPrice (p : Valid F) (e : Aligned F id) (k : Border F id P) (b : Build F P) :
    88 + kept F ≤ F.length + Bundle.totalCost P := by
  have y := relayPrice (B:=fun _ => 0) p (fun _ _ => rfl) e k b
    (fun _ m => List.mem_cons_of_mem _ (b.cover m)) (fun _ _ _ a => a)
    (fun _ _ _ _ h => ⟨[],True.intro,by simp,fun _ m => List.mem_append_right _ (h _ m)⟩)
  rw [show (positions.map (fun _ => 0)).sum = 0 by decide] at y;omega

end
end MC.Cut.Strip.Fold
