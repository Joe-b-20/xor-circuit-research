import RippleExtra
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

/-- Independent pairs of entry sites permit a further improvement
when all entries have two common-stage operands. -/
def Twin (F : List Gate) (r : Nat) :=
  (∀ a ∈ arrivals F r, Basic F a) ∧
  ∃ a d φ ψ, Wave F r a φ ∧ Wave F r d ψ ∧ a ≠ d

def toll (F : List Gate) (r : Nat) :=
  max (Portals.due F r) ((arrivals F r).length +
    if Twin F r then 3 else if Isolates F r then 2 else 0)

theorem localToll (p : Valid F) (r) : CanSave F r (toll F r) := by
  have h : Earns F r ((arrivals F r).length +
      if Twin F r then 3 else if Isolates F r then 2 else 0) := by
    split
    next t =>
      obtain ⟨l,_,_,_,_,u,v,n⟩ := t;exact plusThree u v n l
    split
    next i => exact twoExtra i
    exact ⟨_,Flow.ordinary p _,baseline p r⟩
  unfold toll
  rcases Nat.le_total (Portals.due F r) ((arrivals F r).length +
      if Twin F r then 3 else if Isolates F r then 2 else 0) with k|k
  · rw [Nat.max_eq_right k];exact oldCredit p h
  rw [Nat.max_eq_left k];exact Portals.stronger p r

theorem global (p : Valid F) :
    88 + (blocks.map (toll F)).sum ≤ routedCost F :=
  Trail.aggregate p _ (localToll p)

theorem deficit (p : Valid F) (v : F.length ≤ 87) :
    ∃ r ∈ affected F, Shortage F r ∧ toll F r < frequency F r := by
  obtain ⟨r,u,y,_⟩ := Trail.deficit p v
  exact ⟨r,u,y,Nat.lt_of_not_ge fun z => y (shrink (localToll p r) z)⟩

theorem tight3 (p : Valid F) (v : routedCost F ≤ 92) (u : r ∈ blocks)
    (l : (arrivals F r).length = 3) :
    ¬Isolates F r ∧ TightAt F r seeAt ∧
     ∀ a ∈ arrivals F r, signal F a ∉ stage F →
      (∀ d ∈ arrivals F r, signal F d ∉ stage F → a = d) ∧
      (∀ z, ZeroAt F r seeAt z → z ∈ arrivals F r ∧ ¬Forks F r z) := by
  have h := dueHere p u
  have t : TightAt F r seeAt := by unfold TightAt;unfold Portals.due at h;omega
  have b := ordinaryStrict p r
  refine ⟨?_,t,?_⟩
  · intro n;have := hereEarns p u (twoExtra n);omega
  exact fun _ m n => ⟨fun _ y z => b.rootUnique t (mixedRoot p m n) (mixedRoot p y z),
    fun _ z => ⟨b.onlyEntry t z,b.noFork t z⟩⟩

end
end MC.Cut.Strip.Ripple
