import InputReads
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
open TwoHoles Core.Trim
open MC.Innovations (sums)
noncomputable section
variable {i j : Nat}

theorem inputBitAppears (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (mi : i ∈ axes8) : ∃ x ∈ labels F, x.getLsbD i := by
  obtain ⟨a,h,b⟩ := forcedLabelBit p out (L := (labels F).map fun x => ((0:Nib),x))
    (by simp [List.map_map,Function.comp_def]) i mi
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp (List.mem_filter.mp
    (List.mem_filter.mp (List.mem_filter.mp h).1).1).1
  exact ⟨_,k,b⟩

private theorem bitTouches (mi : i ∈ axes8) (b : x.getLsbD i) :
    x &&& in12 ≠ 0 := by
  intro z
  have t := List.all_eq_true.mp (show axes8.all (fun j => in12.getLsbD j) by native_decide) _ mi
  have v := congrArg (fun a : Mask => a.getLsbD i) z
  simp [t,b] at v

private theorem inputUnit (mi : i ∈ axes8) (k : x ∈ inputs) (b : x.getLsbD i) :
    x = MC.unit i := by
  rcases List.mem_append.mp mi with r|r
  · exact (axisInfo (t:=1) (by decide) r).2.1 _ k b
  exact (axisInfo (t:=2) (by decide) r).2.1 _ k b

theorem onlyUnitOrAux (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (one : F.filter aux2 = [g]) (mi : i ∈ axes8) (j : x ∈ labels F) (b : x.getLsbD i) :
    x = MC.unit i ∨ x = val g := by
  obtain ⟨w,q,no⟩ := (safeLabels p out num).2 _ j
  rcases List.mem_append.mp w with u|u
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp u
    have aux : aux2 a := by simp [aux2,q,no];exact bitTouches mi b
    have k : a ∈ F.filter aux2 := List.mem_filter.mpr ⟨m,aux⟩
    rw [one] at k
    exact .inr (congrArg val (List.mem_singleton.mp k))
  exact .inl (inputUnit mi u b)

private theorem sumsAgree (a : ∀ x ∈ R, x.getLsbD i = x.getLsbD j)
    (h : x ∈ sums R) : x.getLsbD i = x.getLsbD j := by
  induction R generalizing x with
  | nil => simp [sums] at h;simp [h]
  | cons y R ih =>
    have t {z : Mask} (h : z ∈ sums R) := ih (fun _ m => a _ (List.mem_cons_of_mem _ m)) h
    rcases List.mem_append.mp h with u|u
    · exact t u
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp u
    rw [BitVec.getLsbD_xor,BitVec.getLsbD_xor,t m,a _ List.mem_cons_self]

/-- The four required rows distinguish every pair of coordinates. -/
theorem separateInputs (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (mi : i ∈ axes8) (mj : j ∈ axes8)
    (same : ∀ x ∈ labels F, x.getLsbD i = x.getLsbD j) : i = j := by
  have tab : axes8.all fun u => axes8.all fun v => u == v ||
      (primary (col 2)).any fun x =>
        (exterior x).getLsbD u != (exterior x).getLsbD v := by native_decide
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp tab _ mi) _ mj)
    with e|e
  · exact beq_iff_eq.mp e
  obtain ⟨x,m,n⟩ := List.any_eq_true.mp e
  have sub : primary (col 2) ⊆ outputs := by decide
  have k : exterior x ∈ sums ((labels F).filter (fun z => !(primary (col 2)).contains z)) :=
    propagateLabels p out (p.ok.2 x (sub m)) (.inr m)
  exact False.elim (bne_iff_ne.mp n (sumsAgree (fun _ m => same _ (List.mem_filter.mp m).1) k))

/-- For any single exceptional label, missing unit labels can affect only
    one coordinate. Otherwise two columns of the target coincide. -/
theorem oneMissing (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (one : F.filter aux2 = [g])
    (mi : i ∈ axes8) (mj : j ∈ axes8)
    (ai : MC.unit i ∉ labels F) (aj : MC.unit j ∉ labels F) : i = j := by
  have exactly (t : Nat) (mt : t ∈ axes8) (a : MC.unit t ∉ labels F)
      (x : Mask) (h : x ∈ labels F) : x.getLsbD t = true ↔ x = val g := by
    have only (y : Mask) (k : y ∈ labels F) (b : y.getLsbD t) : y = val g :=
      (onlyUnitOrAux p out num one mt k b).resolve_left (fun e => a (e ▸ k))
    refine ⟨only x h,?_⟩
    obtain ⟨y,k,b⟩ := inputBitAppears p out mt
    intro e
    rw [e,←only _ k b]
    exact b
  apply separateInputs p out mi mj
  intro x h
  exact Bool.eq_iff_iff.mpr ((exactly i mi ai x h).trans (exactly j mj aj x h).symm)

theorem sevenUnitInputs (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (cap : (F.filter aux2).length ≤ 1) :
    7 ≤ (axes8.filter fun i => (labels F).contains (MC.unit i)).length := by
  by_cases no : ∀ i ∈ axes8, MC.unit i ∈ labels F
  · rw [List.filter_eq_self.mpr (fun _ m => List.contains_iff_mem.mpr (no _ m))]
    decide
  obtain ⟨i,v⟩ := Classical.not_forall.mp no
  have m := Classical.byContradiction (fun n => v (fun k => False.elim (n k)))
  have a : MC.unit i ∉ labels F := fun s => v (fun _ => s)
  have z : (F.filter aux2).length ≠ 0 := by
    intro e
    obtain ⟨u,k,t,_⟩ := uniqueInput p out num e i m
    exact a (List.mem_map.mpr ⟨u,k,t⟩)
  obtain ⟨g,h⟩ := List.length_eq_one_iff.mp (show (F.filter aux2).length = 1 by omega)
  have ct : axes8.all fun j => ((axes8.filter fun t => t != j).length == 7) := by decide
  have u := beq_iff_eq.mp (List.all_eq_true.mp ct _ m)
  rw [←u]
  apply subLen (List.filter_sublist.nodup (by decide : axes8.Nodup))
  intro j mj
  obtain ⟨mj,neq⟩ := List.mem_filter.mp mj
  refine List.mem_filter.mpr ⟨mj,List.contains_iff_mem.mpr ?_⟩
  exact Classical.byContradiction fun b => bne_iff_ne.mp neq (oneMissing p out num h mj m b a)

#print axioms sevenUnitInputs
end
end MC.Cut.Strip.Fold.Triad.Exterior
