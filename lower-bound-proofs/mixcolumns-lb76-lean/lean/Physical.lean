import Complete94
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

/-- Costs at a selected list of positions, including any box transfers. -/
def charge (F : List Gate) (C : List Nat) (g : Gate) := C.filter (fun i => privateAt F i g)
def Clean (F : List Gate) (C : List Nat) := ∀ i ∈ C, ¬crosses F (block i)
def Taken (F : List Gate) (C : List Nat) (g : Gate) := val g ∈ stage F ∨ ∃ i ∈ C, privateAt F i g

variable {C : List Nat}

theorem cleanOne (p : Valid F) (s : C ⊆ positions) (n : C.Nodup)
    (c : Clean F C) (m : g ∈ F) : (charge F C g).length ≤ 1 := by
  apply Lens.rare (n.filter _)
  intro i a j b l
  obtain ⟨u,y⟩ := List.mem_filter.mp a
  obtain ⟨v,z⟩ := List.mem_filter.mp b
  have q : val g ∉ box (stage F) j F := by simpa using (Bool.and_eq_true_iff.mp z).2
  have h := Lens.commonClean p (s u) (s v) l (c i u) (c j v) (tailVal (List.mem_map_of_mem (f:=val) m))
    (Bool.and_eq_true_iff.mp y).1 (Bool.and_eq_true_iff.mp z).1
  exact h.elim (fun e => q ((boxInfo _ _ _).1 e)) (fun e => q e.2)

theorem oneCharge (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (m : g ∈ F) : (if val g ∈ stage F then 1 else 0) + (charge F C g).length ≤
      if Taken F C g then 1 else 0 := by
  by_cases a : val g ∈ stage F
  · have z : charge F C g = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _ h
      have z := (boxInfo _ i F).1 a
      simp [privateAt,z] at h
    simp [a,z,Taken]
  rw [if_neg a,Nat.zero_add]
  split
  · exact cleanOne p s n c m
  next b =>
    suffices charge F C g = [] by simp [this]
    exact List.filter_eq_nil_iff.mpr fun i u y => b (.inr ⟨i,u,y⟩)

theorem crossSum (F G : List Gate) (g : Gate) (C : List Nat) :
    (C.map fun j => ((g::G).filter (privateAt F j)).length).sum =
    (charge F C g).length + (C.map fun j => (G.filter (privateAt F j)).length).sum := by
  unfold charge
  induction C with
  | nil => simp
  | cons j C h =>
    rw [List.map_cons,List.sum_cons,h,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
    cases privateAt F j g <;> simp <;> omega

/-- A certificate P can claim further physical gates. It need only certify that
each such gate lies outside the paid work of the clean subfamily. -/
theorem separate (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (P : Gate → Bool) (d : ∀ g ∈ F, P g → ¬Taken F C g) :
    kept F + (C.map (Routes.size F)).sum + (F.filter P).length ≤ F.length := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter fun g => (stage F).contains (val g)).length +
      (C.map fun j => (G.filter (privateAt F j)).length).sum + (G.filter P).length ≤ G.length from
    this F (List.Subset.refl _)
  intro G
  induction G with
  | nil =>
    intro _
    rw [List.filter_nil,List.filter_nil,List.length_nil,Nat.zero_add,Nat.add_zero]
    exact Nat.le_of_eq (zeros (by intro x m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m;rfl))
  | cons g G ih =>
    intro sub
    obtain ⟨m,t⟩ := List.cons_subset.mp sub
    have a := ih t
    simp only [List.contains_eq_mem] at a
    have h := oneCharge p s n c m
    have b := d g m
    rw [List.filter_cons,crossSum,List.filter_cons,List.length_cons]
    by_cases y : P g
    · rw [if_neg (b y)] at h
      have e : (charge F C g).length = 0 := by omega
      rw [e]
      have w : val g ∉ stage F := fun a => b y (.inl a)
      simp [w,y];omega
    by_cases w : val g ∈ stage F <;> simp [w,y] at h ⊢ <;> split at h <;> omega
end
end MC.Cut.Strip.Fold.Triad.Physical
