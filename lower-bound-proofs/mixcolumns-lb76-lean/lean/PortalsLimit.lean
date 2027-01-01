import PortalsPhysical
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

theorem sumBound {f g : Nat → Nat} (h : ∀ i ∈ positions, f i ≤ g i) :
    (positions.map f).sum ≤ (positions.map g).sum := by
  suffices ∀ L : List Nat, L ⊆ positions → (L.map f).sum ≤ (L.map g).sum from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => simp
  | cons i L ih =>
    intro m
    obtain ⟨a,b⟩ := List.cons_subset.mp m
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i a) (ih b)

theorem limit (F : List Gate) (r s t : Nat) : total F r s t ≤ budget r s t := by
  apply sumBound
  intro i _
  by_cases a : openTo F r s t i
  · simp [allowance,a,cap,(Bool.and_eq_true_iff.mp a).1]
  simp [allowance,a]

theorem Profile.soloValue (q : Profile F r s s D) (e : arrivals F r = [a]) :
    ¬singleLane (val a.2) := by
  have m : r ∈ affected F := by simp [q.focus]
  obtain ⟨t,i,g,y,z,d⟩ := originIn q.ok (of_decide_eq_true (List.mem_filter.mp m).2)
  have v : (i,g) ∈ arrivals F r :=
    (fromEntry q.ok (a:=(i,g)) (t:=t) (entryMem.mpr ⟨d,y⟩)).1
  rw [e,List.mem_singleton] at v
  subst a;intro l
  have k := (List.mem_filter.mp y.2.1).1
  have x : rest i (val g) ≠ 0 := by
    intro o
    have h : (rest i (val g)).getLsbD t := restBit.mpr ⟨y.2.2.1,z⟩
    simp [o] at h
  have u := span q.ok q.fault.sub q.imports i k d _ (tailVal (List.mem_map_of_mem y.1))
    (used y.2.1) (nonstage y.2.1)
  by_cases h : seeAt i (val g) = 0
  · have b := (q.fault.cheap.resolve_right (fun c => c.1 rfl)).2 _ u x
    exact nonstage y.2.1 (by simpa [Flow.rest,h] using b)
  have f := Lens.intact k (singleOK l) h
  exact x (by simp [Flow.rest,f])

theorem Profile.oneBlock (q : Profile F r s s D) (e : arrivals F r = [a])
    (u : i ∈ positions) (v : j ∈ positions) (b : openTo F r s s i) (c : openTo F r s s j) :
    block i = block j := by
  have aux (i) (b : openTo F r s s i) : seeAt i (val a.2) = val a.2 := by
    obtain ⟨k,m,w⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp b).2
    rw [e,List.mem_singleton] at m;subst k;exact w
  apply Classical.byContradiction;intro n
  have h := overlap u v n (aux j c)
  rw [aux i b] at h;exact q.soloValue e h

theorem Profile.solo (q : Profile F r s s D) (e : arrivals F r = [a]) :
    total F r s s ≤ 8 := by
  have h : ∃ k ∈ blocks, ∀ i ∈ positions, openTo F r s s i → block i = k := by
    by_cases w : ∃ j ∈ positions, openTo F r s s j
    · obtain ⟨j,v,c⟩ := w
      exact ⟨_,blockMem v,fun i u b => q.oneBlock e u v b c⟩
    exact ⟨0,by decide,fun i u b => (w ⟨i,u,b⟩).elim⟩
  obtain ⟨k,m,t⟩ := h
  have v : ∀ k ∈ blocks, (positions.map (fun i => if block i = k then 4 else 0)).sum ≤ 8 := by
    native_decide
  apply Nat.le_trans _ (v k m)
  apply sumBound;intro i u
  by_cases z : openTo F r s s i
  · simp [allowance,z,t _ u z]
  simp [allowance,z]

theorem Profile.exactPrice (q : Profile F r s t D) :
    88 + (arrivals F r).length ≤ F.length + total F r s t ∧
    ((s ≠ t ∧ total F r s t ≤ 10) ∨
      (s = t ∧ (total F r s t ≤ 8 ∨ (2 ≤ (arrivals F r).length ∧ total F r s t ≤ 12 ∧
          ((r=0 ∧ s=2) ∨ (r=2 ∧ s=7)))))) := by
  obtain ⟨m,a,y⟩ := firstArrival q.ok q.focus
  have l := limit F r s t
  refine ⟨q.physical,?_⟩
  rcases areaBound m q.fault.left q.fault.right with ⟨rfl,u⟩|⟨n,k⟩
  · right;refine ⟨rfl,?_⟩
    rcases u with u|⟨u,z⟩
    · exact .inl (by omega)
    by_cases p : 2 ≤ (arrivals F r).length
    · exact .inr ⟨p,by omega,z⟩
    have e : ∃ b, arrivals F r = [b] := by
      generalize arrivals F r = L at y p ⊢
      cases L with
      | nil => contradiction
      | cons b L =>
        have k : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at p;omega)
        exact ⟨b,by rw [k]⟩
    obtain ⟨b,e⟩ := e
    exact .inl (q.solo e)
  exact .inl ⟨n,by omega⟩

end
end MC.Cut.Strip.Portals
