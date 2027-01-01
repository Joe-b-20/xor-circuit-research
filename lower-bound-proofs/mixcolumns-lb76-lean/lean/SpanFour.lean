import MergeAll
import OutsideFour

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes
open Triple
open MC.Innovations (sums)
open Seventh (incoming)
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {F : List Gate} {x y : Mask} {T : List (Nib × Mask)}

def out4 (x : Mask) := x &&& stripe 4
theorem out4Add (x y : Mask) :
    out4 (x ^^^ y) = out4 x ^^^ out4 y := by unfold out4;bv_decide

private theorem edge4 {g : Gate} (m : g ∈ F) (n : incoming g) :
    out4 (Exterior.edge g) ∈ sums (((F.filter Exterior.allExt).map Exterior.edge).map out4) := by
  by_cases z : Triple.ext (Exterior.edge g) = 0
  · have t : out4 (Exterior.edge g) = 0 := by
      unfold Triple.ext stripe at z
      unfold out4 stripe
      bv_decide
    rw [t]
    exact Innovations.zero _
  have e : g ∈ F.filter Exterior.allExt :=
    List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨n,bne_iff_ne.mpr z⟩⟩
  exact sumsContains (List.mem_map_of_mem (List.mem_map_of_mem e))

theorem support4 (wf : wellFormed F) (m : x ∈ wires F) (n : ¬Triple.quiet x) :
    out4 x ∈ sums (((F.filter Exterior.allExt).map Exterior.edge).map out4) := by
  revert n
  apply ancestors (P := fun y => ¬Triple.quiet y →
    out4 y ∈ sums (((F.filter Exterior.allExt).map Exterior.edge).map out4)) wf _ _ m
  · intro y j _ u
    have t : inputs.all (fun x => Triple.quiet x || out4 x == 0) := by native_decide
    have k := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp t _ j)).resolve_left u
    rw [beq_iff_eq.mp k]
    exact Innovations.zero _
  intro g i a b v
  have one : Triple.quiet g.1 → ¬Triple.quiet g.2 := by
    intro q t
    apply v
    simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q t ⊢
    unfold val
    bv_decide
  rw [val,out4Add]
  by_cases l : Triple.quiet g.1
  · have j := edge4 i (by simp [incoming,v,l])
    rw [Exterior.edge,if_pos l] at j
    exact Innovations.add j (b (one l))
  by_cases r : Triple.quiet g.2
  · have j := edge4 i (by simp [incoming,v,r])
    rw [Exterior.edge,if_neg l] at j
    exact Innovations.add (a l) j
  exact Innovations.add (a l) (b r)

private def cold (a : Nib × Mask) := !touching1or2 a

private theorem outside4 (w : ∀ a ∈ T,
    a.2 ∈ inputs ∨ a.2 &&& in12 = 0) :
    sums ((T.map Prod.snd).map out4) ⊆ sums (((T.filter cold).map Prod.snd).map out4) := by
  apply Innovations.included
  intro y m
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp j
  by_cases c : cold a = true
  · exact sumsContains (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,c⟩)))
  have t : a.2 &&& in12 ≠ 0 := by simpa [cold,touching1or2] using c
  have tab : inputs.all (fun v => (v &&& in12 == 0) || out4 v == 0) :=
    by native_decide
  have j := List.all_eq_true.mp tab a.2
      ((w a k).resolve_right t)
  rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp j).resolve_left (fun u => t (beq_iff_eq.mp u)))]
  exact Innovations.zero _

private def selected4 := primary (col 4)

private theorem selectedSpec : selected4.length = 4 ∧ selected4 ⊆ outputs ∧
    selected4.all (fun x => !quiet x) = true ∧
    (sums (selected4.map out4)).Nodup := by native_decide

/-- Four independent stripe-4 projections must come from tokens disjoint from stripes 1 and 2. -/
theorem fourCold (p : Valid F) {T : List (Nib × Mask)}
    (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 &&& in12 = 0)
    (h : ((F.filter Exterior.allExt).map Exterior.edge).map out4 ⊆ Innovations.sums ((T.map Prod.snd).map out4)) :
    4 + (T.filter touching1or2).length ≤ T.length := by
  obtain ⟨sz,out,vis,nd⟩ := selectedSpec
  have v : sums (selected4.map out4) ⊆ sums (((F.filter Exterior.allExt).map Exterior.edge).map out4) := by
    apply Innovations.included
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact support4 p.ok.1 (p.ok.2 _ (out j)) (by simpa using List.all_eq_true.mp vis _ j)
  have s : sums (((F.filter Exterior.allExt).map Exterior.edge).map out4) ⊆ sums ((T.map Prod.snd).map out4) := by
    exact Innovations.included (fun _ m => h m)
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
