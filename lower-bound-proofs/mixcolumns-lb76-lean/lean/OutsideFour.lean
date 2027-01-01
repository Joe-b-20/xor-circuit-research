import CollapseBound

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes
open Triple
open MC.Innovations (sums)
open Seventh (incoming)
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {F : List Gate} {x y : Mask} {T : List (Nib × Mask)}

private def out4 (x : Mask) := x &&& stripe 4
private theorem linear4 (x y : Mask) :
    out4 (x ^^^ y) = out4 x ^^^ out4 y := by unfold out4;bv_decide

private theorem visible4 (p : Valid F) (m : x ∈ wires F) (n : ¬Triple.quiet x) :
    out4 x ∈ sums (((F.filter Exterior.extEntry).map Exterior.edge).map out4) := by
  have h := Exterior.visible124 p.ok m n
  have hit := List.mem_map_of_mem (f:=out4) h
  rw [Exterior.mapSums linear4,Exterior.sources124,List.map_map] at hit
  have same (x : Mask) : out4 (Triple.ext x) = out4 x := by
    unfold out4 Triple.ext stripe
    bv_decide
  have eq : out4 ∘ (fun g => Triple.ext (Exterior.edge g)) = out4 ∘ Exterior.edge := by
    funext g
    exact same _
  rw [eq,same] at hit
  rwa [List.map_map]

private def cold (a : Nib × Mask) := !touching1or2 a

private theorem outside4 (w : ∀ a ∈ T,
    a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) :
    sums ((T.map Prod.snd).map out4) ⊆ sums (((T.filter cold).map Prod.snd).map out4) := by
  apply Innovations.included
  intro y m
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp j
  by_cases c : cold a = true
  · exact sumsContains (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,c⟩)))
  have t : a.2 &&& in12 ≠ 0 := by simpa [cold,touching1or2] using c
  have tab : (inputs ++ primary (col 2)).all (fun v => (v &&& in12 == 0) || out4 v == 0) :=
    by native_decide
  have j := List.all_eq_true.mp tab a.2
      (List.mem_append.mpr ((w a k).imp_right (fun v => v.resolve_right t)))
  rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp j).resolve_left (fun u => t (beq_iff_eq.mp u)))]
  exact Innovations.zero _

private def selected4 := primary (col 4)

private theorem selectedSpec : selected4.length = 4 ∧ selected4 ⊆ outputs ∧
    selected4.all (fun x => !quiet x) = true ∧
    (sums (selected4.map out4)).Nodup := by native_decide

/-- Four independent stripe-4 projections must come from tokens disjoint from stripes 1 and 2. -/
theorem fourOutside (p : Valid F) {T : List (Nib × Mask)}
    (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0)
    (h : (F.filter Exterior.extEntry).map Exterior.edge ⊆ Innovations.sums (T.map Prod.snd)) :
    4 + (T.filter touching1or2).length ≤ T.length := by
  obtain ⟨sz,out,vis,nd⟩ := selectedSpec
  have v : sums (selected4.map out4) ⊆ sums (((F.filter Exterior.extEntry).map Exterior.edge).map out4) := by
    apply Innovations.included
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact visible4 p (p.ok.2 _ (out j)) (by simpa using List.all_eq_true.mp vis _ j)
  have s : sums (((F.filter Exterior.extEntry).map Exterior.edge).map out4) ⊆ sums ((T.map Prod.snd).map out4) := by
    rw [← Exterior.mapSums linear4,← Exterior.mapSums linear4]
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (Innovations.included (fun _ t => h t) j)
  have a := Sharing.length_le nd (fun _ m => outside4 w (s (v m)))
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,List.length_map,List.length_map,sz] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  have split (L : List (Nib × Mask)) :
      (L.filter cold).length + (L.filter touching1or2).length = L.length := by
    unfold cold
    induction L with
    | nil => rfl
    | cons c xs ih =>
      rw [List.filter_cons,List.filter_cons]
      cases e : touching1or2 c <;> simp only [Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons] <;> omega
  exact Nat.le_trans (Nat.add_le_add b (Nat.le_refl _)) (Nat.le_of_eq (split T))

end MC.Cut.Strip.Fold.Triad.TwoHoles
