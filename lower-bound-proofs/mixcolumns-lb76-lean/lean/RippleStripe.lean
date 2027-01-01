import RippleAllPairs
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

def InStripe (F : List Gate) (r t : Nat) :=
  ∀ a ∈ arrivals F r, localTo t (signal F a)

theorem oneSpace (t : Nat) : Space (localTo t) := by
  refine ⟨by simp [localTo],?_⟩
  intro x y a b;unfold localTo at *;bv_decide

theorem allLow (p : Valid F) (s : t ∈ positions) (v : InStripe F r t)
    (d : dropHigh j) (b : block j = r) (n : ¬Portals.view j t)
    (m : x ∈ wires F) (u : usedAt F (j-1) x) : x ∈ box (stage F) j F := by
  have l := (prevPlain d).2
  have a : j = 1 ∨ j = 4 := by simpa [dropHigh] using d
  have w : j ∈ positions := by rcases a with rfl|rfl <;> decide
  let P := fun x => usedAt F (j-1) x → x ∈ box (stage F) j F
  suffices P x from this u
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ y _ _ => (boxInfo _ _ _).1 ((stageInfo p.fr).1 y)
  intro g y f h z
  by_cases e : val g ∈ stage F
  · exact (boxInfo _ _ _).1 e
  obtain ⟨o,u⟩ := p.closed _ y _ l z
  apply acceptAll y (f o) (h u) d _ p.ok.1 p.fr
  have k := Portals.span p (oneSpace t) v _ l ((blockEq d).trans b) _
    (tailVal (List.mem_map_of_mem y)) z e
  have eq := (viewLaw w s k).trans (if_neg n)
  have mask : Lens.window (j-1) &&& stripe j = 0 ∧ Lens.window j &&& stripe j = stripe j := by
    rcases a with rfl|rfl <;> decide
  rw [(freeAt a).2.1]
  unfold Flow.rest seeAt at eq;bv_decide

theorem noDuplicate (p : Valid F) (s : t ∈ positions) (v : InStripe F r t)
    (m : a ∈ arrivals F r) (y : d ∈ arrivals F r) (eq : a.2 = d.2) : a = d := by
  have step (a d : Spot) (m : a ∈ arrivals F r) (y : d ∈ arrivals F r)
      (eq : a.2 = d.2) (l : dropHigh d.1) (k : a.1 = d.1-1) : False := by
    obtain ⟨g,u,b,nz⟩ := arrival.mp y
    have n : ¬Portals.view d.1 t := by
      intro h
      have w := Harbor.hidden p y
      rw [viewLaw (List.mem_filter.mp u).1 s (v d y),if_pos h] at w
      exact nz w
    have use := used (arrival.mp m).2.1;rw [k,eq] at use
    have z := allLow p s v l b n (tailVal (List.mem_map_of_mem g)) use
    have := (List.mem_filter.mp u).2
    simp [privateAt,z] at this
  apply Prod.ext _ eq
  apply Classical.byContradiction;intro e
  obtain ⟨_,u,x,_⟩ := arrival.mp m
  obtain ⟨_,w,b,_⟩ := arrival.mp y
  rcases sameBlock (List.mem_filter.mp u).1 (List.mem_filter.mp w).1 e (x.trans b.symm)
    with ⟨o,h⟩|⟨o,h⟩
  · exact step a d m y eq o h
  exact step d a y m eq.symm o h

theorem stripeSavings (p : Valid F) (e : Edit F ρ) (s : t ∈ positions) (v : InStripe F r t) :
    (arrivals F r).length ≤ savings F ρ := by
  apply e.paidOnce p _ _ (fun _ m => ⟨_,m⟩)
  exact injMapND ((slotsDistinct p).filter _) (fun _ m _ n h => noDuplicate p s v m n h)

def stripeCost (t i : Nat) := if Portals.view i t then 4 else 0
def totalStripe (t : Nat) := (positions.map (stripeCost t)).sum

theorem stripeDamage (p : Valid F) (f : affected F = [r]) (e : Edit F ρ)
    (s : t ∈ positions) (v : InStripe F r t) : changed ρ ≤ totalStripe t := by
  have one (i) (u : i ∈ positions) : damages ρ i ≤ stripeCost t i := by
    unfold stripeCost;split
    · exact wrongSize ρ u
    next n =>
      have y : wrong ρ i = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x m
        obtain ⟨a,b⟩ := List.mem_filter.mp m
        have g : Space (fun z => z = 0) := ⟨rfl,by intro x y l h;simp [l,h]⟩
        have h := e.outputSpan p u g (by
          intro q l w _
          by_cases z : leak F q = 0
          · simp [z,seeAt]
          obtain ⟨j,d,h⟩ := erasedAt p f l w z
          rw [←h,viewLaw u s (v _ d),if_neg n]) a
        have := bne_iff_ne.mp b;unfold Harbor.diff at h;bv_decide
      simp [damages,y]
  suffices ∀ L : List Nat, L ⊆ positions →
      (L.map (damages ρ)).sum ≤ (L.map (stripeCost t)).sum from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    intro h;obtain ⟨a,b⟩ := List.cons_subset.mp h
    exact Nat.add_le_add (one i a) (ih b)

end
end MC.Cut.Strip.Ripple
