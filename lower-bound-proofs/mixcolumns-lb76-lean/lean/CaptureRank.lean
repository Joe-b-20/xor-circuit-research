import HighCost
import ProjectionPairRank

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.UpperInputs
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open MC.Innovations (sums)
open Exterior (tag captured shortCost shortRows)
open MC.Peel (projection)
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
variable {F : List Gate} {x : Mask}

/-- Keep coordinates of stripe 6 except that its first bit records parity.
    Projection now recovers the two high parts of the boundary tag. -/
private def shear (x : Mask) : Mask := (x &&& ~~~0x40) ||| (tag x &&& 0x40)
private def sideMask := stripe 5 ||| 0x40

private theorem linear (x y : Mask) : shear (x ^^^ y) = shear x ^^^ shear y := by
  unfold shear;rw [Exterior.tagX];bv_decide

private theorem commuting (x : Mask) :
    projection sideMask (shear (part x)) = projection sideMask (tag x) := by
  unfold part shear sideMask projection tag stripe Mask;bv_decide

private theorem mapBound (v : x ∈ Exterior.boundary F) :
    projection sideMask x ∈ sums (((basis F).map shear).map (projection sideMask)) := by
  let W := (F.filter Seventh.incoming).map (fun g =>
    if Triple.quiet g.1 then Exterior.exterior g.1 else Exterior.exterior g.2)
  change x ∈ sums (W.map tag) at v
  have a := MC.Peel.projectSpan sideMask v
  refine Innovations.included (L:=(W.map tag).map (projection sideMask))
    (T:=((basis F).map shear).map (projection sideMask)) ?_ a
  intro y m
  obtain ⟨t,k,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,k₁,rfl⟩ := List.mem_map.mp k
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp k₁
  obtain ⟨b,i⟩ := List.mem_filter.mp u
  have e : (if Triple.quiet g.1 then Exterior.exterior g.1 else Exterior.exterior g.2) =
      Exterior.exterior (Exterior.edge g) := by rw [Exterior.edge];split <;> rfl
  rw [e,Exterior.tagExt,←commuting]
  by_cases h : part (Exterior.edge g) = 0
  · rw [h,show projection sideMask (shear 0) = 0 by decide]
    exact Innovations.zero _
  apply MC.Peel.generator
  exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_map_of_mem
    (f:=fun g => part (Exterior.edge g)) (List.mem_filter.mpr
      ⟨b,Bool.and_eq_true_iff.mpr ⟨i,bne_iff_ne.mpr h⟩⟩)))

private def independentKeys : Word → Word
  | [] => []
  | x :: w =>
    let B := independentKeys w
    if (sums B).contains x then B else x::B

private theorem sub (L : Word) : independentKeys L ⊆ L := by
  induction L with
  | nil => exact List.nil_subset _
  | cons x L ih =>
    simp only [independentKeys]
    split
    · exact List.subset_cons_of_subset _ ih
    exact List.cons_subset.mpr ⟨List.mem_cons_self,List.subset_cons_of_subset _ ih⟩

private def keys : Word := [0x20202000,0x20200020,0x20002020,0x00202020,
  0x00002060,0x00202040,0x20200040,0x20000060]
private def pass (L : Word) : Bool :=
  let B := independentKeys L
  decide (sums B).Nodup && decide (shortCost L.length ≤ B.length) &&
    B.all fun x => projection sideMask x == x
private def subsets : Word → List Word
  | [] => [[]]
  | x :: L => let S := subsets L; S ++ S.map (x :: ·)

private theorem covers (z : Mask → Bool) (L : Word) : L.filter z ∈ subsets L := by
  induction L with
  | nil => simp [subsets]
  | cons x L ih =>
    rw [List.filter_cons,subsets];split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    exact List.mem_append_left _ ih

private theorem test : (subsets keys).all pass := by native_decide

private theorem checked (z : Mask → Bool) : pass (keys.filter z) :=
  List.all_eq_true.mp test _ (covers z keys)

theorem capturedCost (p : Valid F) :
    7 + shortCost (Exterior.captured F shortRows).length ≤ (F.filter hit).length := by
  let z := fun a => (Exterior.boundary F).contains a
  have vk : (Exterior.captured F shortRows).map tag = keys.filter z := by
    change List.map tag (shortRows.filter (z ∘ tag)) = _
    rw [← List.filter_map,show shortRows.map tag = keys by native_decide]
  have ck := checked z
  simp only [pass,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ck
  obtain ⟨⟨nd,l⟩,off⟩ := ck
  have b : independentKeys (keys.filter z) ⊆ sums (((basis F).map shear).map (projection sideMask)) := by
    intro x v
    have m := List.contains_iff_mem.mp (show (Exterior.boundary F).contains x from
      (List.mem_filter.mp (sub _ v)).2)
    have y := mapBound m
    rwa [off _ v] at y
  let T := (sevenRows.map part).map shear
  have a : (sums T).Nodup ∧ T.all (fun x => projection sideMask x == 0) := by
    unfold T;native_decide
  have s : T ⊆ sums ((basis F).map shear) := by
    rw [←Exterior.mapSums linear]
    intro x h
    obtain ⟨v,u,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp u
    exact List.mem_map_of_mem (required p m)
  have t := MC.Peel.doubleRank a.1 s (C:=sideMask) (fun x h => beq_iff_eq.mp (List.all_eq_true.mp a.2 x h)) nd b
  rw [←vk,List.length_map] at l
  rw [show T.length = 7 by rfl,List.length_map,basis,List.length_map,←vk] at t
  omega
#print axioms capturedCost
end MC.Cut.Strip.Fold.Triad.QuietRoutes.UpperInputs
