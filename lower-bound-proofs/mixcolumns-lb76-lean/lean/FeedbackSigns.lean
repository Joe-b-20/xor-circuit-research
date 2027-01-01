import MapTime
import FlowSigns

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Dual MC.Footprint MC.Ports
open Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open MC.Reverse (primary subLen)
open Exterior (hit)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F : List Gate} {T L : List (Nib × Mask)} {U : List Nib} {v w k : Nib}

private theorem decode (h : Exterior.single k) : codeBit (corresponding k) = k := by
  rcases h with rfl|rfl|rfl|rfl <;> native_decide

private theorem payment (h : Exterior.early F T) (v : Nib) (t : v ∉ [0,1,2,4,8])
    (x : Exterior.cheap (feedMap T v) U) : feedMap T v ∈ U ++ (pastRows T).map (fun a => codeBit a.2) := by
  apply List.mem_append.mpr
  rcases x with y|y
  · right
    have a : feedMap T v ≠ 0 := fun e => t (List.mem_cons.mpr (.inl (mapInject h (e.trans (mapZero T).symm))))
    have s : Exterior.single (feedMap T v) := by
      have := (List.mem_cons.mp y).resolve_left a
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using this
    have u : hit (corresponding (feedMap T v)) T ≠ 0 := by
      intro b
      have eq : v = feedMap T v := mapInject h (mapFix s b).symm
      exact t (eq.symm ▸ y)
    have mem : corresponding (feedMap T v) ∈ primary (col 2) := by
      have tab : ∀ k : Nib, corresponding k ∈ primary (col 2) := by native_decide
      exact tab _
    have j := pastMem (hitExists u) mem
    rwa [decode s] at j
  exact .inl y
theorem feedSigns (h : Exterior.early F T) (w : ∀ a ∈ L, a.2 ∈ inputs) (e : Exterior.known L U)
    (q : ∀ i ∈ axes8, reads (atBit L i) = feedMap T (columnSig i)) :
    16 ≤ L.length + U.length + (pastRows T).length := by
  let V := U ++ (pastRows T).map (fun a => codeBit a.2)
  let f := fun i => V.contains (feedMap T (columnSig i))
  have a (i) (m : i ∈ axes8) : 2 ≤ (atBit L i).length + (if f i then 1 else 0) := by
    have s := q i m
    have tab : axes8.all (fun i => !([0,1,2,4,8] : List Nib).contains (columnSig i)) := by native_decide
    have t : columnSig i ∉ [0,1,2,4,8] := by simpa using List.all_eq_true.mp tab i m
    match j : atBit L i with
    | [] =>
      rw [j,reads] at s
      have a := mapInject h (s.symm.trans (mapZero T).symm)
      exact (t (List.mem_cons.mpr (.inl a))).elim
    | [x] =>
      have b : x ∈ atBit L i := by simp [j]
      rw [j,reads,reads,Exterior.zerosR] at s
      have v : f i := by
        have u := e _ (List.mem_filter.mp b).1
        rw [s] at u
        exact List.contains_iff_mem.mpr (payment h _ t u)
      rw [if_pos v];simp
    | _::_::_ => simp only [List.length_cons];omega
  have cost (I : List Nat) (b : I ⊆ axes8) :
      2 * I.length ≤ countOn L I + (I.filter f).length := by
    unfold countOn
    induction I with
    | nil => simp
    | cons i I ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp b
      have := ih n;have ai := a i m
      rw [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      split <;> split at ai <;> first | contradiction | simp only [List.length_cons] <;> omega | omega
  have t := cost axes8 (List.Subset.refl _)
  have v : (((axes8.filter f).map columnSig).map (feedMap T)).Nodup := by
    have nd : (axes8.map columnSig).Nodup := by native_decide
    have m := (List.Sublist.map columnSig (show List.Sublist (axes8.filter f) axes8 from List.filter_sublist)).nodup nd
    apply List.pairwise_map.mpr
    exact m.imp fun a e => a (mapInject h e)
  have z : ((axes8.filter f).map columnSig).map (feedMap T) ⊆ V := by
    intro x m;obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp r
    exact List.contains_iff_mem.mp (List.mem_filter.mp b).2
  have k := subLen v z
  unfold V at k
  rw [List.length_map,List.length_map,List.length_append,List.length_map] at k
  rw [show axes8.length = 8 by decide] at t
  have := allAxes w;omega

theorem feedbackBound (h : Exterior.early F T)
    (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0)
    (e : Exterior.known T U) (q : ∀ i, reads (atBit T i) = columnSig i) :
    16 ≤ (T.filter touching1or2).length + U.length := by
  have g : Exterior.known (pureInputs T) U :=
    fun _ m => e _ (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have r (i : Nat) (m : i ∈ axes8) :
      reads (atBit (pureInputs T) i) = feedMap T (columnSig i) := by
    have z := splitSignature i m T
    rw [q] at z
    have y (v : Nib) : feedMap T v = v ^^^ contribute T v := by
      unfold feedMap contribute
      bv_decide
    rw [y];bv_decide
  have := feedSigns h (pureIn w) g r
  have := elems T
  omega
end MC.Cut.Strip.Fold.Triad.TwoHoles
