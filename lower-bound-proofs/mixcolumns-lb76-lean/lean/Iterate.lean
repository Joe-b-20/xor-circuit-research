import Triple36
namespace MC.Peel
open MC.Innovations MC.Reverse MC.Footprint
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F : List Gate} {A B C D x : Mask} {U T : List Mask} {n : Nat}

/-- Among the gates touching A, at least n have already been charged.
    The remaining budget must span the C-part of every wire touching A. -/
def Reserve (F : List Gate) (A C : Mask) (n : Nat) :=
  ∃ K : List Mask, n + K.length ≤ (F.filter (active A)).length ∧
    ∀ x ∈ wires F, x &&& A ≠ 0 → x &&& C ∈ sums K

private theorem basis (Y : List Mask) :
    ∃ V : List Mask, V ⊆ Y ∧ Y ⊆ sums V ∧ (sums V).Nodup := by
  induction Y with
  | nil => exact ⟨[],List.Subset.refl _,List.nil_subset _,by simp [sums]⟩
  | cons a Y ih =>
    obtain ⟨V,b,c,d⟩ := ih
    by_cases h : a ∈ sums V
    · exact ⟨V,fun _ m => List.mem_cons_of_mem _ (b m),List.cons_subset.mpr ⟨h,c⟩,d⟩
    refine ⟨a::V,List.cons_subset.mpr ⟨List.mem_cons_self,fun _ m => List.mem_cons_of_mem _ (b m)⟩,
      List.cons_subset.mpr ⟨generator List.mem_cons_self,fun _ m => List.mem_append.mpr (.inl (c m))⟩,
      List.nodup_append.mpr ⟨d,List.pairwise_map.mpr
        (List.Pairwise.imp (fun f e => f ((BitVec.xor_right_inj a).mp e)) d),?_⟩⟩
    intro x nx y ny eq
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp ny
    have v := add nx m
    rw [eq,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at v
    exact h v

theorem startReserve (ok : Computes F) (p : n ≤ (F.filter (charged A)).length)
    (i : ∀ x ∈ inputs, x &&& A ≠ 0 → x &&& C = 0) :
    Reserve F A C n := by
  have h := Fringe.span (A:=0) (L:=[]) ok i (by simp)
  have eq : Fringe.entering 0 A = join A := by
    funext g;apply Bool.eq_iff_iff.mpr
    simp [Fringe.entering,Fringe.marked,join]
  rw [eq,List.nil_append] at h
  refine ⟨_,?_,fun x m u => h x m (by simp) u⟩
  have := partition F A 0
  have e : F.filter (Fringe.marked A 0) = [] := by
    apply List.filter_eq_nil_iff.mpr;intro y _;simp [Fringe.marked]
  rw [e,List.length_nil,show A ||| 0 = A by bv_decide] at this
  rw [List.length_map];omega

/-- Spend independent rows that vanish on the next mask D. Keep only a
    basis of the remaining projection. No estimate on later gates is used. -/
theorem Reserve.reduce (r : Reserve F A C n) (dc : C &&& D = D)
    (s : U ⊆ wires F) (m : ∀ x ∈ U, x &&& A ≠ 0 ∧ x &&& D = 0)
    (b : independent (U.map (projection C))) :
    Reserve F A D (n + U.length) := by
  obtain ⟨K,l,h⟩ := r
  obtain ⟨V,j,k,d⟩ := basis (K.map (projection D))
  have u : U.map (projection C) ⊆ sums K := by
    intro y my;obtain ⟨x,q,rfl⟩ := List.mem_map.mp my;exact h x (s q) (m x q).1
  have z : ∀ y ∈ U.map (projection C), projection D y = 0 := by
    intro y q;obtain ⟨x,t,rfl⟩ := List.mem_map.mp q
    have := (m x t).2;unfold projection;bv_decide
  have v : V ⊆ sums (K.map (projection D)) := fun _ q => generator (j q)
  have a := doubleRank (nodup b) u z d v
  rw [List.length_map] at a
  refine ⟨V,by omega,?_⟩
  intro x q t
  have w := projectSpan D (h x q t)
  rw [show projection D (x &&& C) = x &&& D by unfold projection;bv_decide] at w
  exact (included (fun _ g => k g)) w

/-- Extend the charged set to a disjoint new band. Cancellations from
    earlier layers are covered by the reserve. -/
theorem Reserve.extend (r : Reserve F A C n) (p : Computes F)
    (init : ∀ x ∈ inputs, x &&& B ≠ 0 → x &&& C = 0)
    (t : T ⊆ outputs) (d : (T.map (Fringe.key B)).Nodup)
    (h : ∀ x ∈ T, x &&& A = 0 ∧ x &&& B ≠ 0 ∧ x &&& B ∉ inputs.map (Fringe.key B)) :
    Reserve F (A ||| B) C (n + T.length) := by
  obtain ⟨K,l,j⟩ := r
  have a := Fringe.span p init j
  have y := Fringe.count p t d h
  have v : (F.filter (active A)).length + (F.filter (Fringe.marked A B)).length =
      (F.filter (active (A ||| B))).length := by
    have k := partition F A 0
    have e : F.filter (Fringe.marked A 0) = [] := by
      apply List.filter_eq_nil_iff.mpr;intro u _;simp [Fringe.marked]
    rw [e,List.length_nil,show A ||| 0 = A by bv_decide] at k
    have := partition F A B
    omega
  refine ⟨K ++ (F.filter (Fringe.entering A B)).map (fun g => val g &&& C),?_,?_⟩
  · rw [List.length_append,List.length_map];omega
  intro x m w
  by_cases b : x &&& A = 0
  · exact a x m b (by bv_decide)
  exact (included (L:=K) (fun _ q => generator (List.mem_append_left _ q))) (j x m b)

theorem Reserve.bound (r : Reserve F A C n) : n ≤ (F.filter (active A)).length := by
  obtain ⟨_,b,_⟩ := r;omega
end MC.Peel
