import RippleCopies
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

theorem install (p : Valid F) (f : affected F = [r]) (b : Build F P) (m : a ∈ arrivals F r) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + extra F a ∧
      ∀ i ∈ positions, correction F a i ∈ Bundle.stock Q i := by
  rw [extra];split
  next h =>
    refine ⟨P,b,stays _,by omega,?_⟩
    intro i s
    apply Harbor.here
    unfold correction;split
    · exact List.mem_cons.mpr ((baseMem p s h).imp_right fun k => b.cover k)
    exact List.mem_cons_self
  next n =>
    obtain ⟨Q,y,l,rc,z⟩ := loan p f b m n
    refine ⟨Q,y,l,rc,?_⟩
    intro i s;unfold correction;split
    next a1 =>
      by_cases d : block i = r
      · exact here Q i (List.mem_cons_of_mem _ (y.cover (inside p m n s d a1).2.2))
      have h : Hit F r a i := ⟨s,d,a1.1⟩
      rw [externalFull p f m n h];exact z _ h
    exact here Q i List.mem_cons_self

theorem priceBoth (p : Valid F) (f : affected F = [r])
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d) (e : Edit F ρ)
    (U V : Nat → Bool) (u : ∀ i ∈ positions, receives F a i → U i)
    (v : ∀ i ∈ positions, receives F d i → V i) :
    88 + savings F ρ ≤ F.length + extra F a + extra F d + sum2 U V := by
  obtain ⟨P,b,w,t⟩ := e.allocation p
  obtain ⟨Q,y,l,rc,z⟩ := install p f b ((c a).mpr (.inl rfl))
  obtain ⟨R,h,k,tr,o⟩ := install p f y ((c d).mpr (.inr rfl))
  have fix (i) (s : i ∈ positions) : Makes (Bundle.stock R i) i (fee2 (U i) (V i)) := by
    have supply := (b.stock w i s).trans ((l.store i).trans (k.store i))
    exact patchPlane s (fun _ m => supply (haveOutput p ρ s m))
      (fun _ m => correct2 p f e c s m) (k.store i (z _ s)) (o _ s)
      (fun n => if_neg (fun j => n (u _ s j))) (fun n => if_neg (fun j => n (v _ s j)))
  have := h.finishOn (S:=Bundle.stock R) (B:=fun i => fee2 (U i) (V i))
    (fun _ _ => List.Subset.refl _) fix
  unfold sum2;omega

theorem basicSplit (p : Valid F) (f : affected F = [r]) (k : r = 0 ∨ r = 3)
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d)
    (n : signal F a ∉ stage F) (b : Basic F d) (ne : a.2 ≠ d.2) :
    78 ≤ F.length := by
  have m := (c a).mpr (.inl rfl)
  have v := (c d).mpr (.inr rfl)
  obtain ⟨ρ,e⟩ := editExists p
  obtain ⟨l,h,u⟩ := basicBand p f m (basicOf p m n) (by
    intro z w eq;rcases (c _).mp w with rfl|rfl
    · rfl
    exact (ne eq.symm).elim) k
  obtain ⟨j,y,w⟩ := basicBand p f v b (by
    intro z w eq;rcases (c _).mp w with rfl|rfl
    · exact (ne eq).elim
    rfl) k
  have z := priceBoth p f c e _ _ u w
  have q : extra F a = 1 := if_neg n
  have := duplicates p e m n v b ne
  have := bandPair _ (by simpa using k : r ∈ [0,3]) _ h _ y
  omega

end
end MC.Cut.Strip.Ripple
