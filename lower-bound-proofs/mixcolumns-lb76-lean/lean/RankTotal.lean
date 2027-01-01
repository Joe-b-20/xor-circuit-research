import RankDebit
import RankTerms
import RankHigh
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint Routes Lens Harbor Portals
set_option maxHeartbeats 6500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G : List Gate} {ρ : Mask → Mask} {i : Nat} {P : Bundle.Plan} {b : Nat → Nat}

theorem total (k : Build F P) (u : ∀ i ∈ positions, billAt i ≤
    feeAt (stage P.root) i + Bundle.size P i + 4 + b i) :
    83 ≤ Bundle.totalCost P + (positions.map b).sum := by
  have t (L : List Nat) (s : L ⊆ positions) :
      (L.map billAt).sum ≤ (L.map (feeAt (stage P.root))).sum +
        (L.map (Bundle.size P)).sum + 4*L.length + (L.map b).sum := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      have a := ih n;have y := u _ m
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  have y := t _ (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at y
  have n : (positions.map (feeAt (stage P.root))).sum ≤ kept P.root :=
    Nat.le_trans (feesAt _) (stageInfo k.fr).2.2.2.2
  unfold Bundle.totalCost;omega

/-- A criterion directly on output discrepancies. No hypothesis on the
number, locations, or rank of the original imports. -/
def Quiet (ρ : Mask → Mask) :=
  ∀ i ∈ positions, ∀ x ∈ primary (col i),
    if dropHigh i then (x ^^^ ρ x) &&& mask i = 0
    else if i = 3 ∨ i = 7 then localTo 7 (x ^^^ ρ x) else ρ x = x

def loss (F : List Gate) (ρ : Mask → Mask) (i : Nat) :=
  if i = 3 ∨ i = 7 then (keys F ρ i 7).length + (if i = 7 then 5 else 0) else 0

theorem bill (p : Valid F) (e : Edit F ρ) (c : Quiet ρ)
    (k : Build F P) (w : ∀ x ∈ wires F, Have F P x (ρ x)) (s : i ∈ positions) :
    billAt i ≤ feeAt (stage P.root) i + Bundle.size P i + 4 + loss F ρ i := by
  have out (x) (m : x ∈ primary (col i)) : ρ x ∈ Bundle.stock P i :=
    (w _ (p.ok.2 _ (over _ s m))).localAt _ s (selected m)
  have r := k.ready i s
  have z := c i s
  have d := Back.purePlus k.fr
  by_cases h : dropHigh i
  · have v := high s h (stageInfo k.fr).2.2.1 (Bundle.permits P h)
      (ρ:=ρ) (fun x m => by simpa only [if_pos h] using z x m) r out
    unfold Bundle.size;omega
  unfold Bundle.stock at out
  rw [Bundle.plain _ h] at r out
  have a : feeAt (0::stage P.root) i = feeAt (stage P.root) i := by
    unfold feeAt;rw [Back.bookUnit,Back.bookUnit]
  unfold Bundle.size loss
  split
  next l =>
    have v := lastTwo l d r out (fun x m => by simpa only [if_neg h,if_pos l] using z x m)
      (fun _ m => spanKeys p e s 7 m)
    rw [a] at v;omega
  next l =>
    have y : primary (col i) ⊆ (P.run i).map val ++ (0::stage P.root) := by
      intro x m
      have eq : ρ x = x := by simpa only [if_neg h,if_neg l] using z x m
      rw [←eq];exact out x m
    have v := intact s h d r y
    rwa [a] at v

theorem price (p : Valid F) (e : Edit F ρ) (c : Quiet ρ) :
    78 + savings F ρ ≤ F.length + (keys F ρ 3 7).length + (keys F ρ 7 7).length := by
  obtain ⟨P,k,w,t⟩ := e.allocation p
  have z := total k (b:=loss F ρ) (fun _ => bill p e c k w)
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at z
  simp [loss] at z
  omega

theorem quietBand (p : Valid F) (q : Band F 7) (e : Edit F ρ) : Quiet ρ := by
  intro i s x m
  have v := p.ok.2 _ (over i s m)
  have u := onlyBand p q e v
  split
  next h =>
    have z : mask i &&& stripe 7 = 0 := by
      have y : i = 1 ∨ i = 4 := by simpa [dropHigh] using h
      rcases y with rfl|rfl <;> decide
    unfold localTo Harbor.diff at u;bv_decide
  next h =>
    split
    · exact u
    next d =>
      by_cases b : i = 0
      · subst i;exact zeroSafe p q e m
      have z : Lens.window i &&& stripe 7 = 0 :=
        (show ∀ j ∈ positions, ¬dropHigh j → ¬(j = 3 ∨ j = 7) → j ≠ 0 →
          Lens.window j &&& stripe 7 = 0 by native_decide) _ s h d b
      by_cases n : x ∈ stage F
      · exact e.stable _ n
      have y := e.fits p v n _ s (selected m)
      have a := dest s m
      unfold localTo Harbor.diff at u;unfold seeAt at a y;bv_decide

theorem band78 (p : Valid F) (q : Band F 7) : 78 ≤ F.length := by
  obtain ⟨ρ,e⟩ := editExists p
  have := price p e (quietBand p q e)
  have := separate37 p q ρ
  omega

theorem escape77 (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ ¬Band F 7 := by
  obtain ⟨F,w,f,u⟩ := prune_computes h
  exact ⟨F,⟨w,f⟩,u,fun q => by have := band78 ⟨w,f⟩ q;omega⟩
end
end MC.Cut.Strip.RankEdit
