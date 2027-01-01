import MergeTrace
import PaletteWeight
import ReadCost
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
open Core.Trim TwoHoles
theorem readsPlus (L D : List (Nib × Mask)) :
    TwoHoles.reads (L++D) = TwoHoles.reads L ^^^ TwoHoles.reads D := by
  induction L with
  | nil => simp [TwoHoles.reads]
  | cons a L ih => rw [List.cons_append,TwoHoles.reads,TwoHoles.reads,ih,BitVec.xor_assoc]

theorem readEq (L D : List (Nib × Mask)) (i : Nat) (h : TwoHoles.reads (atBit (L++D) i) = columnSig i) :
    TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i) := by
  unfold atBit at *
  rw [List.filter_append,readsPlus] at h
  rw [← h];bv_decide

theorem smallSet (p : Reach [] U) (h : recorded L U) :
    ∃ V, V.length ≤ 5 ∧ known L V := by
  let A : List Nib := [3,5,6,7,9,10,11,12,13,14,15]
  let V := A.filter (fun i => U.contains i)
  have d : V.Nodup := (List.filter_sublist).nodup (by unfold A;decide)
  have sub : V ⊆ U := fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have o : ∀ i ∈ A, i ∉ ([0,1,2,4,8] : List Nib) := by unfold A;decide
  have full : ∀ i : Nib, i ∈ [0,1,2,4,8] ∨ i ∈ A := by unfold A;native_decide
  refine ⟨V,Palette.cap p V d sub (fun _ m => o _ (List.mem_filter.mp m).1),?_⟩
  intro a m
  exact (full a.1).imp_right (fun t => List.mem_filter.mpr ⟨t,
    List.contains_iff_mem.mpr (h (List.mem_map_of_mem m))⟩)

theorem rootRead (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = labels F ∧
      early F L ∧ D.length = over F ∧ (∀ a ∈ D, link (base F) a.2) ∧
      (∀ i, TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i)) ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  obtain ⟨L,D,V,u,v,q,j,a,b,c,d,r,t,l,m⟩ := allTraces p out
  exact ⟨L,D,V,u,v,q,j,fun i => readEq L D i (actualReads a b c d i),r,t,l,m⟩

theorem singleRead (k : Nib) (x : Mask) (i : Nat) :
    columnSig i ^^^ TwoHoles.reads (atBit [(k,x)] i) =
      (if x.getLsbD i then columnSig i ^^^ k else columnSig i) := by
  cases e : x.getLsbD i <;> simp [e,atBit,TwoHoles.reads]

theorem singleLink (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1) :
    ∃ (V : List Nib) (r : Nib) (x : Mask), link (base F) x ∧
      Reach [] V ∧ r ∈ V ∧ (∀ i ∈ axes8,
        (if x.getLsbD i then columnSig i ^^^ r else columnSig i) ∈ V) := by
  obtain ⟨L,D,V,u,_,q,j,e,_,t,l,m⟩ := rootRead p out
  obtain ⟨⟨r,x⟩,rfl⟩ := List.length_eq_one_iff.mp (q.trans n)
  refine ⟨V,r,x,j _ List.mem_cons_self,t,m List.mem_cons_self,?_⟩
  intro i mi
  rw [←singleRead,←e]
  exact l (exactReadsMem p out num z u i mi)

theorem signatureCases (p : Reach [] U) (h : k ∈ U)
    (m : ∀ i ∈ axes8, (if x.getLsbD i then columnSig i ^^^ k else columnSig i) ∈ U) :
    (k = 5 ∨ k = 10 ∨ k = 15) ∧ (∀ r ∈ U, r = 5 ∨ r = 10 ∨ r = 15 → r = k) := by
  apply Palette.resultStrong p h
  have s : [9,3,6,12,14,13,11,7] ⊆ axes8.map columnSig := by native_decide
  intro r w
  obtain ⟨i,a,rfl⟩ := List.mem_map.mp (s w)
  have := m _ a
  split at this
  · exact .inr this
  exact .inl this
end MC.Cut.Strip.Fold.Triad.Exterior
