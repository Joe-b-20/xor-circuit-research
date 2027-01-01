import PortalsClass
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

def dark (r s t i : Nat) := block i == r && hiddenAt i s t
theorem darkDown (s₁ : s ∈ positions) (s₂ : t ∈ positions) (d : dropHigh i)
    (b : dark r s t i) : dark r s t (i-1) := by
  obtain ⟨y,k⟩ := Bool.and_eq_true_iff.mp b
  have h : ∀ i ∈ positions, ∀ s ∈ positions, ∀ t ∈ positions,
      dropHigh i → hiddenAt i s t → hiddenAt (i-1) s t := by native_decide
  have j : i=1 ∨ i=4 := by simpa [dropHigh] using d
  exact Bool.and_eq_true_iff.mpr ⟨by rw [blockEq d];exact y,
    h i (by rcases j with rfl|rfl <;> decide) _ s₁ _ s₂ d k⟩

theorem Profile.clean (q : Profile F r s t D) (u : i ∈ positions)
    (v : block i ≠ r) : ¬crosses F (block i) := by
  intro e
  have a : block i ∈ affected F := List.mem_filter.mpr ⟨blockMem u,decide_eq_true e⟩
  rw [q.focus] at a;exact v (List.mem_singleton.mp a)

theorem Profile.part (q : Profile F r s t D) (u : i ∈ positions)
    (d : dark r s t i) (m : x ∈ wires F) (v : usedAt F i x) (n : x ∉ stage F) :
    D (rest i x) :=
  span q.ok q.fault.sub q.imports _ u (beq_iff_eq.mp (Bool.and_eq_true_iff.mp d).1) _ m v n

theorem Profile.clear (q : Profile F r s t D) (u : i ∈ positions)
    (d : ¬dark r s t i) (m : x ∈ wires F) (v : usedAt F i x) (n : x ∉ stage F) :
    seeAt i x = x := by
  by_cases e : block i = r
  · have b := span q.ok q.fault.sub q.imports _ u e _ m v n
    apply Classical.byContradiction;intro l
    have h := q.fault.erase u b (by unfold Flow.rest;bv_decide)
      (by unfold Flow.rest seeAt;bv_decide)
    exact d (Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr e,h⟩)
  exact withinBlock q.ok u (q.clean u e) m n v

theorem Profile.arrivalDark (q : Profile F r s t D) (m : a ∈ arrivals F r) :
    dark r s t a.1 := by
  obtain ⟨_,u,y,k⟩ := arrival.mp m
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr y,
    q.fault.erase (List.mem_filter.mp u).1 (q.imports a m) k ?_⟩
  have h (x) : seeAt a.1 (rawIn F a.1 x) = 0 := by
    unfold rawIn;split <;> simp only [Flow.rest,seeAt] <;> bv_decide
  have x := h a.2.1;have z := h a.2.2
  unfold signal Flow.incoming;unfold seeAt at x z ⊢;bv_decide

theorem Profile.allBox (q : Profile F r s t D) (d : dropHigh j)
    (b : dark r s t j) (m : x ∈ wires F) (u : usedAt F (j-1) x) :
    x ∈ box (stage F) j F := by
  have k := darkDown q.fault.left q.fault.right d b
  have l := (prevPlain d).2
  have a : j = 1 ∨ j = 4 := by simpa [dropHigh] using d
  have w : j ∈ positions := by rcases a with rfl|rfl <;> decide
  let P := fun x => usedAt F (j-1) x → x ∈ box (stage F) j F
  suffices P x from this u
  apply ancestors (P:=P) q.ok.ok.1 _ _ m
  · exact fun _ y _ _ => (boxInfo _ _ _).1 ((stageInfo q.ok.fr).1 y)
  intro g y f h v
  by_cases n : val g ∈ stage F
  · exact (boxInfo _ _ _).1 n
  obtain ⟨p,z⟩ := q.ok.closed _ y _ l v
  apply acceptAll y (f p) (h z) d _ q.ok.ok.1 q.ok.fr
  have o := q.fault.off w (q.part l k (tailVal (List.mem_map_of_mem y)) v n)
    (Bool.and_eq_true_iff.mp b).2
  have e : Lens.window (j-1) &&& stripe j = 0 ∧ Lens.window j &&& stripe j = stripe j := by
    rcases a with rfl|rfl <;> decide
  rw [(freeAt a).2.1]
  unfold Flow.rest seeAt at o;bv_decide

end
end MC.Cut.Strip.Portals
