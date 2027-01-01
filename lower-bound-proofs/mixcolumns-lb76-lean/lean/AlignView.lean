import AlignCore
import DuoFresh
import CommonTuned
import SideBudget
import LowRank
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side.Optimal
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F L K : List Gate} {g : Gate} {i j : Nat} {x : Mask} {f : Nib → Nib}
variable {H : List MC.Side.Val}

theorem activeBasis (p : Valid F) (s : Triple.Pair i j)
    (cap : (F.filter Triple.live).length ≤ 26) (u : 1 ≤ (P F i j).length) :
    ∃ L, L ⊆ transfers F j ∧ (nibSums (L.map (signal i j))).Nodup ∧ L.Nodup ∧
      (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)) ∧
      (activeList F j).length ≤ 13 + L.length := by
  obtain ⟨L,b,n,w⟩ := basisNib (transfers F j) (signal i j)
  have nd : (transfers F j).Nodup := ((gatesND p.fr).filter _).filter _
  refine ⟨L,b.subset,n,nd.sublist b,w,?_⟩
  have v := Shear.lowRankPure p s (L.map (signal i j)) (by
    intro g m
    obtain ⟨r,t⟩ := List.mem_filter.mp m
    exact coversAll p s w (tailVal (List.mem_map_of_mem r)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp t).2))
  rw [show (L.map (signal i j)).length = L.length from List.length_map _] at v
  have := sideBudget p s cap
  unfold activeList
  omega

private theorem paidMem {v : MC.Side.Val} (r : MC.Side.Reach H v) :
    v ∈ MC.Side.base ∨ v ∈ MC.Side.targets ∨ v ∈ H := by
  cases r with
  | base m => exact .inl m
  | step _ _ m => exact .inr m

private theorem removeTargets {v : MC.Side.Val} (r : MC.Side.Reach H v) :
    MC.Side.Reach (H.filter (fun t => !MC.Side.targets.contains t)) v := by
  induction r with
  | base m => exact .base m
  | step l r m a b =>
    rename_i x y
    apply MC.Side.Reach.step a b
    rcases m with m|m
    · exact .inl m
    by_cases v : x ^^^ y ∈ MC.Side.targets
    · exact .inl v
    exact .inr (List.mem_filter.mpr ⟨m,by simp [v]⟩)

theorem targetNotBase : ∀ t ∈ MC.Side.targets, t ∉ MC.Side.base := by native_decide

theorem fixedThirteen {A : List MC.Side.Val} (n : A.length ≤ 13)
    (w : ∀ t ∈ MC.Side.targets, MC.Side.Reach A t) (sub : MC.Side.targets ⊆ A) :
    ∃ H, Opt H ∧ A.Perm (MC.Side.targets ++ H) ∧ A.Nodup := by
  let B := A.filter MC.Side.targets.contains
  let H := A.filter (fun t => !MC.Side.targets.contains t)
  have part : (B ++ H).Perm A := List.filter_append_perm _ _
  have inc : MC.Side.targets ⊆ B := fun _ m =>
    List.mem_filter.mpr ⟨sub m,List.contains_iff_mem.mpr m⟩
  have nd : MC.Side.targets.Nodup := by decide
  have b := subLen nd inc
  have len := part.length_eq
  rw [List.length_append] at len
  have size : MC.Side.targets.length = 8 := by decide
  have r : ∀ t ∈ MC.Side.targets, MC.Side.Reach H t := fun t m => removeTargets (w t m)
  have o := optimal (show H.length ≤ 5 by omega) r
  obtain ⟨h,l,e⟩ := MC.Side.Optimal.clean o
  have perm := part.symm.trans ((permTight nd inc (by omega)).symm.append_right H)
  refine ⟨H,o,perm,perm.nodup_iff.mpr (List.nodup_append.mpr ⟨nd,h,?_⟩)⟩
  intro a m b k v
  exact (e b k).2 (v ▸ m)

structure View (F : List Gate) (i j : Nat) (L K : List Gate) (f : Nib → Nib)
    (H : List MC.Side.Val) : Prop where
  factor : (L ++ K).Perm (activeList F j)
  lin : f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y
  exc : Drops F K i j f
  opt : Opt H
  perm : (K.map (fun g => tuned j i f (val g))).Perm (MC.Side.targets ++ H)
  nd : (K.map (fun g => tuned j i f (val g))).Nodup
  closed : ClosedOn F i j f H

theorem viewOf (p : Valid F) (s : Triple.Pair i j) (sub : L ⊆ transfers F j)
    (ind : (nibSums (L.map (signal i j))).Nodup) (nd : L.Nodup)
    (cap : (activeList F j).length ≤ 13 + L.length) :
    ∃ K f H, View F i j L K f H := by
  obtain ⟨K,f,t,l,e⟩ := dropFit p sub nd ind
  let A := K.map (fun g => tuned j i f (val g))
  have size : A.length ≤ 13 := by
    have := t.length_eq
    rw [List.length_append] at this
    rw [show A.length = K.length from List.length_map _]; omega
  have b (x : Mask) (m : x ∈ wires F) : MC.Side.Reach A (tuned j i f x) :=
    tunedReach p s l e m
  have r (y : MC.Side.Val) (m : y ∈ MC.Side.targets) :
      MC.Side.Reach A y ∧ y ∈ A := by
    obtain ⟨x,u,rfl⟩ := List.mem_map.mp (targetSources s l.1 m)
    have q := b x (p.ok.2 x u)
    refine ⟨q,?_⟩
    -- Reach alone allows free intermediate targets. Trace their real births.
    have cover : ∀ z ∈ wires F, tuned j i f z ∈ MC.Side.base ∨ tuned j i f z ∈ A := by
      intro z mz
      exact tunedClosure p.ok.1 (List.Subset.refl F) s l e
        (fun t => t ∈ MC.Side.base ∨ t ∈ A) (fun _ a => .inl a)
        (fun g _ k _ _ => .inr (List.mem_map_of_mem k)) mz
    exact (cover x (p.ok.2 x u)).resolve_left (targetNotBase _ m)
  obtain ⟨H,o,perm,n⟩ := fixedThirteen size (fun t m => (r t m).1) (fun t m => (r t m).2)
  refine ⟨K,f,H,t,l,e,o,perm,n,?_⟩
  intro x m
  rw [List.append_assoc]
  rcases paidMem (b x m) with a|a|a
  · exact List.mem_append_left _ a
  · exact List.mem_append_right _ (List.mem_append_left _ a)
  exact List.mem_append_right _ (perm.mem_iff.mp a)
end
end MC.Cut.Strip.Fold.Triad.TwoGap
