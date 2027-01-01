import PortalsTrace
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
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

def area (r s t j : Nat) := shown j s t && positions.any (fun i =>
  dark r s t i && (s != t || Lens.window i &&& Lens.window j != 0))

def cap (r s t i : Nat) : Nat := if area r s t i then 4 + if s = t then 0 else 1 else 0
def budget (r s t : Nat) := (positions.map (cap r s t)).sum

theorem areaBound (u : r ∈ blocks) (v : s ∈ positions) (w : t ∈ positions) :
    (s = t ∧ (budget r s t ≤ 8 ∨ (budget r s t = 12 ∧
        ((r=0 ∧ s=2) ∨ (r=2 ∧ s=7))))) ∨
    (s ≠ t ∧ budget r s t ≤ 10) := by
  have h : ∀ r ∈ blocks, ∀ s ∈ positions, ∀ t ∈ positions,
    (s = t ∧ (budget r s t ≤ 8 ∨ (budget r s t = 12 ∧
        ((r=0 ∧ s=2) ∨ (r=2 ∧ s=7))))) ∨
    (s ≠ t ∧ budget r s t ≤ 10) := by native_decide
  exact h _ u _ v _ w

theorem areaUp (u : r ∈ blocks) (v : s ∈ positions) (w : t ∈ positions)
    (z : dropHigh i) (a : area r s t (i-1)) : area r s t i := by
  have h : ∀ r ∈ blocks, ∀ s ∈ positions, ∀ t ∈ positions, ∀ i ∈ positions,
      dropHigh i → area r s t (i-1) → area r s t i := by native_decide
  have l : i = 1 ∨ i = 4 := by simpa [dropHigh] using z
  exact h _ u _ v _ w _ (by rcases l with rfl|rfl <;> decide) z a

def openTo (F : List Gate) (r s t i : Nat) := area r s t i &&
  decide (∃ a ∈ arrivals F r, seeAt i (val a.2) = val a.2)
def allowance (F : List Gate) (r s t i : Nat) : Nat :=
  if openTo F r s t i then 4 + if s=t then 0 else 1 else 0
def total (F : List Gate) (r s t : Nat) := (positions.map (allowance F r s t)).sum

theorem openUp (u : r ∈ blocks) (v : s ∈ positions) (w : t ∈ positions)
    (z : dropHigh i) (a : openTo F r s t (i-1)) : openTo F r s t i := by
  obtain ⟨l,d⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨x,m,h⟩ := of_decide_eq_true d
  exact Bool.and_eq_true_iff.mpr ⟨areaUp u v w z l,decide_eq_true
    ⟨x,m,Echo.visibleUp h (.inr ⟨z,rfl⟩)⟩⟩

def Near (F : List Gate) (D : Mask → Prop) (r s t i : Nat) (x y : Mask) :=
  D (x ^^^ y) ∧ (x ≠ y → openTo F r s t i)

theorem Near.ident (l : Space D) (r s t i : Nat) (x : Mask) :
    Near F D r s t i x x := ⟨by simpa using l.zero,fun n => (n rfl).elim⟩

theorem Near.add {a b : Mask} (l : Space D) (v : Near F D r s t i x y)
    (w : Near F D r s t i a b) : Near F D r s t i (x ^^^ a) (y ^^^ b) := by
  refine ⟨?_,?_⟩
  · rw [show x ^^^ a ^^^ (y ^^^ b) = x ^^^ y ^^^ (a ^^^ b) from by bv_decide]
    exact l.add v.1 w.1
  intro n
  by_cases h : x = y
  · exact w.2 (fun e => n (by rw [h,e]))
  exact v.2 h

theorem Profile.near (q : Profile F r s t D) (a : i ∈ positions) (o : dark r s t i)
    (b : j ∈ positions) (l : ¬dark r s t j) (m : x ∈ wires F) (u : usedAt F i x)
    (v : usedAt F j x) (n : x ∉ stage F) :
    Near F D r s t j x (seeAt i x) := by
  have k := q.part a o m u n
  have z := q.clear b l m v n
  refine ⟨k,?_⟩
  intro e
  have nz : rest i x ≠ 0 := by unfold Flow.rest;bv_decide
  have h := q.fault.full b k nz (by unfold Flow.rest seeAt;unfold seeAt at z;bv_decide)
  refine Bool.and_eq_true_iff.mpr ⟨?_,decide_eq_true (q.seen a o b l m u v n nz)⟩
  refine Bool.and_eq_true_iff.mpr ⟨h,List.any_eq_true.mpr ⟨i,a,Bool.and_eq_true_iff.mpr ⟨o,?_⟩⟩⟩
  by_cases y : s = t
  · have w : rest i x ∈ stage F :=
      (q.fault.cheap.resolve_right (fun r => r.1 y)).2 _ k nz
    have p : seeAt i x ≠ 0 := fun f => n (by simpa [Flow.rest,f] using w)
    have d : Lens.window i &&& Lens.window j ≠ 0 := by
      intro g;unfold seeAt at p z;bv_decide
    simp;exact .inr d
  simp [y]

end
end MC.Cut.Strip.Portals
