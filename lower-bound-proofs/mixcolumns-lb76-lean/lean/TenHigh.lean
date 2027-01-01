import FourProfiles
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act)
open TwoGap.Shear (odd)
variable {a b : Mask}

private theorem keyNib (x : Mask) : nib 7 (key x) = nib 7 x := by
  unfold nib key stripe;bv_decide

private theorem occKey (p : Valid F) (m : x ∈ wires F) (n : nib 7 x ≠ 0) :
    key x ∈ (base F).map key := by
  have v : ¬ quiet x := by
    intro u
    apply n
    rw [←keyNib,(keyZero x).mp u]
    rfl
  obtain ⟨y,k,e,_⟩ := keyAncestor p.ok.1 m v
  exact List.mem_map.mpr ⟨y,k,e⟩

theorem tenHigh (p : Valid F) (a1 : a ∈ wires F) (b1 : b ∈ wires F)
    (an : ¬act a) (bn : ¬act b) (a0 : nib 7 a ≠ 0) (b0 : nib 7 b ≠ 0)
    (ao : odd a = false) (bo : odd b = false) (ab : nib 7 a ≠ nib 7 b) :
    ∃ A : Word, A.length = 10 ∧ A.Nodup ∧ A ⊆ (base F).map key ∧ ∀ y ∈ A, ¬act y := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧
      odd w ∧ nib 7 w ≠ 0)) := by unfold S; native_decide
  have table (y : Mask) (m : y ∈ S.map key) :
      y ∈ (base F).map key ∧ ¬act y ∧ odd y := by
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,s,o,n⟩ := of_decide_eq_true (List.all_eq_true.mp check _ j)
    have h : x ∈ wires F :=
      v.elim (fun u => List.mem_append_right _ u) (fun u => p.ok.2 _ u)
    rw [actKey,oddKey]
    exact ⟨occKey p h n,s,o⟩
  have ne : key a ≠ key b := fun h =>
    ab (by rw [←keyNib a,←keyNib b,h])
  have i : key a ∉ S.map key := fun m => by have := (table _ m).2.2; simp [oddKey,ao] at this
  have j : key b ∉ S.map key := fun m => by have := (table _ m).2.2; simp [oddKey,bo] at this
  refine ⟨key a::key b::S.map key,by rfl,?_,?_,?_⟩
  · exact List.nodup_cons.mpr ⟨by simp [ne,i],List.nodup_cons.mpr ⟨j,by unfold S; native_decide⟩⟩
  · exact List.cons_subset.mpr ⟨occKey p a1 a0, List.cons_subset.mpr ⟨occKey p b1 b0,
      fun _ m => (table _ m).1⟩⟩
  intro y m
  rcases List.mem_cons.mp m with rfl|r
  · rwa [actKey]
  rcases List.mem_cons.mp r with rfl|s
  · rwa [actKey]
  exact (table _ s).2.1
end MC.Cut.Strip.Fold.Triad.Exterior
