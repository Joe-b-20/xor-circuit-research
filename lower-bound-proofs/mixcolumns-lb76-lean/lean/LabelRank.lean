import LabelCheck
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Label
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side (Val)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

/-- A closed superset of the legal pure values suffices. -/
theorem poolExcludes (p : Valid F) (s : Triple.Pair i j) (S R : List Nib)
    (b : ∀ g ∈ M F i j, nib i (val g) ∈ S)
    (addS : ∀ x ∈ S, ∀ y ∈ S, x ^^^ y ∈ S)
    (K : List Val) (sub : MC.Side.targets ++ P F i j ⊆ K)
    (k : Slice.blockedAt K S R) : False := by
  simp only [Slice.blockedAt,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true',
    List.all_eq_true,Bool.or_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨zero,add⟩,init⟩,inside⟩,mix⟩,step⟩,bad⟩ := k
  have h := spaceClosed p s S R _ b addS zero add (fun _ v => init _ v)
    (fun x v u => (inside x v).resolve_left (by simp [u]))
    (fun x v u => (mix x (sub v)).resolve_left (by simp [u]))
    (fun x v y w u => (step x v y w).resolve_left (by simp [sub u]))
  have imp (Y : List Val) (h : MC.Side.targets ⊆ Y) (z : MC.Side.targets.all Y.contains = false) : False := by
    have t : MC.Side.targets.all Y.contains = true := List.all_eq_true.mpr (fun _ v => List.contains_iff_mem.mpr (h v))
    rw [t] at z; contradiction
  exact imp _ h bad

theorem poolCover {a : Nib} (k : ∀ x ∈ P F i j, x.extractLsb' 0 4 = a) :
    MC.Side.targets ++ P F i j ⊆ pool [a] := by
  have t : ∀ x : Val, x ∈ pool [x.extractLsb' 0 4] := by native_decide
  intro x w
  rcases List.mem_append.mp w with u|u
  · exact List.mem_append_left _ u
  rw [←k x u]
  exact t x

/-- A single standard pure low label costs four independent mixed signals,
    however many different heights appear above that label. -/
theorem oneFull (p : Valid F) (s : Triple.Pair i j) {a : Nib} (ma : a ∈ standard)
    (k : ∀ x ∈ P F i j, x.extractLsb' 0 4 = a)
    (V : List Nib) (coverV : ∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) :
    4 ≤ V.length := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨u,v,w,b⟩ := padThree V (by omega)
  obtain ⟨S,m,t⟩ := Slice.cover u v w
  have bound : ∀ g ∈ M F i j, nib i (val g) ∈ S := by
    intro g mg
    obtain ⟨y,z⟩ := List.mem_filter.mp mg
    exact t (b (coverV _ (tailVal (List.mem_map_of_mem y))
      (bne_iff_ne.mp (Bool.and_eq_true_iff.mp z).2)))
  have no (R : List Nib) := poolExcludes p s S R bound (Slice.valid S m).1 _ (poolCover k)
  exact (Bool.or_eq_true_iff.mp (oneCheck _ ma _ m)).elim (no S) (no _)

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Label
