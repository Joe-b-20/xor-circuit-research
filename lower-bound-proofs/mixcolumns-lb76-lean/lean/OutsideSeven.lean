import PathTime
import SpareFlow

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes
open Triple
open MC.Innovations (sums)
open Exterior (edge)
open Seventh (incoming)
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {F : List Gate} {x y : Mask} {T : List (Nib × Mask)}

private def out46 (x : Mask) := x &&& (stripe 4 ||| stripe 6)
private theorem linear46 (x y : Mask) :
    out46 (x ^^^ y) = out46 x ^^^ out46 y := by unfold out46;bv_decide

/-- Visible wires get all their 4/6 information through the incoming labels. -/
private theorem visible46 (p : Valid F) (m : x ∈ wires F) :
    quiet x ≠ true → out46 x ∈ sums ((Exterior.labels F).map out46) := by
  apply ancestors (P := fun y =>
    quiet y ≠ true → out46 y ∈ sums ((Exterior.labels F).map out46)) p.ok.1 _ _ m
  · intro y my _ nq
    have init : inputs.all (fun x => quiet x || out46 x == 0) := by native_decide
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp init _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  · intro g mg a b nq
    have one : quiet g.1 = true → quiet g.2 ≠ true := by
      intro u v
      apply nq
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at u v ⊢
      unfold val;bv_decide
    rw [val,linear46]
    by_cases l : quiet g.1 = true
    · have w : g.1 ∈ Exterior.labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [Seventh.incoming,nq,l]⟩,by simp [Exterior.edge,l]⟩
      exact Innovations.add (sumsContains (List.mem_map_of_mem w)) (b (one l))
    by_cases r : quiet g.2 = true
    · have w : g.2 ∈ Exterior.labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [Seventh.incoming,nq,r]⟩,by simp [Exterior.edge,l]⟩
      exact Innovations.add (a l) (sumsContains (List.mem_map_of_mem w))
    exact Innovations.add (a l) (b r)

private def cold (a : Nib × Mask) := !touching1or2 a

private theorem outside46 (w : ∀ a ∈ T,
    a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) :
    sums ((T.map Prod.snd).map out46) ⊆ sums (((T.filter cold).map Prod.snd).map out46) := by
  apply Innovations.included
  intro y m
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp j
  by_cases c : cold a = true
  · exact sumsContains (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,c⟩)))
  have t : a.2 &&& in12 ≠ 0 := by simpa [cold,touching1or2] using c
  have tab : (inputs ++ primary (col 2)).all (fun v => (v &&& in12 == 0) || out46 v == 0) :=
    by native_decide
  have j := List.all_eq_true.mp tab a.2
      (List.mem_append.mpr ((w a k).imp_right (fun v => v.resolve_right t)))
  rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp j).resolve_left (fun u => t (beq_iff_eq.mp u)))]
  exact Innovations.zero _

private def selected46 := primary (col 4) ++ (primary (col 7)).take 3

private theorem selectedSpec : selected46.length = 7 ∧ selected46 ⊆ outputs ∧
    selected46.all (fun x => !quiet x) = true ∧
    (sums (selected46.map out46)).Nodup := by native_decide

/-- Four independent stripe-4 projections and three independent stripe-6
    projections must come from tokens disjoint from stripes 1 and 2. -/
theorem sevenOutside (p : Valid F) {T : List (Nib × Mask)}
    (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0)
    (h : Exterior.labels F ⊆ Innovations.sums (T.map Prod.snd)) :
    7 + (T.filter touching1or2).length ≤ T.length := by
  obtain ⟨sz,out,vis,nd⟩ := selectedSpec
  have v : sums (selected46.map out46) ⊆ sums ((Exterior.labels F).map out46) := by
    apply Innovations.included
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact visible46 p (p.ok.2 _ (out j)) (by simpa using List.all_eq_true.mp vis _ j)
  have s : sums ((Exterior.labels F).map out46) ⊆ sums ((T.map Prod.snd).map out46) := by
    rw [← Exterior.mapSums linear46,← Exterior.mapSums linear46]
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (Innovations.included (fun _ t => h t) j)
  have a := Sharing.length_le nd (fun _ m => outside46 w (s (v m)))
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
