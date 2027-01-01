import MergeCollapse
import ReadPush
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
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section

/-- The eight affected bit positions at which the total correction does
not vanish. Several correction slots can cancel on one coordinate. -/
def changes (D : List (Nib × Mask)) :=
  axes8.filter fun i => TwoHoles.reads (atBit D i) != 0

/-- The payment for a singleton produced by feeding back a previous output.
Time makes the corresponding linear transformation injective. -/
theorem payFixed (h : early F T) (k : Nib) (t : k ∉ [0,1,2,4,8])
    (j : feedMap T k ∈ [0,1,2,4,8]) :
    feedMap T k ∈ (pastRows T).map (fun a => codeBit a.2) := by
  have a : feedMap T k ≠ 0 := fun e =>
    t (List.mem_cons.mpr (.inl (mapInject h (e.trans (mapZero T).symm))))
  have s : single (feedMap T k) := by
    have := (List.mem_cons.mp j).resolve_left a
    simpa only [List.mem_cons,List.not_mem_nil,or_false] using this
  have u : hit (corresponding (feedMap T k)) T ≠ 0 :=
    fun b => t (by rwa [show k = feedMap T k from mapInject h (mapFix s b).symm])
  have tab : ∀ x : Nib, corresponding x ∈ primary (col 2) := by native_decide
  have v := pastMem (hitExists u) (tab _)
  have d : ∀ x : Nib, single x → codeBit (corresponding x) = x := by
    rintro x (rfl|rfl|rfl|rfl) <;> native_decide
  rwa [d _ s] at v

/-- Each of the eight input positions has a different signature, even
after eliminating earlier output rows. Positions with corrections are
accounted for once, including when several repeated roots contribute. -/
theorem correctionCost (h : early F T) (p : Reach [] U) (V : List Nib)
    (e : ∀ i ∈ axes8, TwoHoles.reads (atBit T i) =
      columnSig i ^^^ TwoHoles.reads (atBit D i)) :
    3 ≤ (changes D).length + (readMisses T (V++U)).length +
      (pastRows T).length + V.length := by
  let W := (uniq U).filter (fun x => !([0,1,2,4,8] : List Nib).contains x)
  have n : W.Nodup := (List.filter_sublist).nodup (nodup_uniq U)
  have a : W ⊆ U := fun _ m => mem_uniq.mp (List.mem_filter.mp m).1
  have b : ∀ x ∈ W, x ∉ [0,1,2,4,8] := by
    intro x j;simpa using (List.mem_filter.mp j).2
  have short := Palette.cap p W n a b
  let f := fun i => feedMap T (columnSig i)
  have nd : (axes8.map f).Nodup := by
    have z : (axes8.map columnSig).Nodup := by native_decide
    rw [show axes8.map f = (axes8.map columnSig).map (feedMap T) by rw [List.map_map];rfl]
    exact List.pairwise_map.mpr (z.imp fun a e => a (mapInject h e))
  have sub : axes8.map f ⊆ (changes D).map f ++
      (readMisses T (V++U)).map f ++ (pastRows T).map (fun a => codeBit a.2) ++ V ++ W := by
    intro x m
    obtain ⟨i,j,rfl⟩ := List.mem_map.mp m
    simp only [List.mem_append]
    by_cases g : TwoHoles.reads (atBit D i) ≠ 0
    · exact .inl (.inl (.inl (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨j,bne_iff_ne.mpr g⟩)))))
    have eq : directSig T i = f i := by
      rw [directSig,e i j,Classical.byContradiction g,zerosR]
      unfold f feedMap contribute
      bv_decide
    by_cases y : f i ∈ [0,1,2,4,8]
    · have tab : axes8.all (fun i => !([0,1,2,4,8] : List Nib).contains (columnSig i)) := by native_decide
      have t : columnSig i ∉ [0,1,2,4,8] := by simpa using List.all_eq_true.mp tab i j
      exact .inl (.inl (.inr (payFixed h _ t y)))
    by_cases o : directSig T i ∈ V++U
    · rw [eq] at o
      rcases List.mem_append.mp o with l|l
      · exact .inl (.inr l)
      exact .inr (List.mem_filter.mpr ⟨mem_uniq.mpr l,by simpa using y⟩)
    exact .inl (.inl (.inl (.inr (List.mem_map_of_mem (List.mem_filter.mpr ⟨j,by simpa using o⟩)))))
  have := subLen nd sub
  simp only [List.length_append,List.length_map,show axes8.length = 8 by decide] at this
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
