import MergeCharge
import ResetBudget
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
open Triple (ext)
variable {P : Word}
def resets (F : List Gate) := excess (collapse (resetRoots F))
def selected (F : List Gate) := (F.filter extEntry).map edge

theorem transfer (h : I ⊆ F.filter incoming) (w : x ∈ I.map val ++ base F) :
    x ∈ (I.filter (fun g => !reset g)).map val ++ resetRoots F := by
  rcases List.mem_append.mp w with a|a
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp a
    by_cases v : reset g
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem
        (List.mem_filter.mpr ⟨(List.mem_filter.mp (h m)).1,v⟩)))
    exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [v]⟩))
  exact List.mem_append_right _ (List.mem_append_right _ a)

theorem cutForest (h : I ⊆ F.filter incoming) (f : forest (base F) I) :
    forest (resetRoots F) (I.filter (fun g => !reset g)) := by
  induction I with
  | nil => trivial
  | cons g G ih =>
    obtain ⟨e,a,c,f'⟩ := f
    have sub := (List.cons_subset.mp h).2
    rw [List.filter_cons];split
    · exact ⟨e,a,transfer sub c,ih sub f'⟩
    exact ih sub f'

theorem retained (F : List Gate) :
    (F.filter incoming).filter (fun g => !reset g) = F.filter keepEntry := by
  rw [List.filter_filter];congr 1;funext g;exact Bool.and_comm _ _

theorem resetLocate (m : x ∈ wires F) (u : quiet x ≠ true) :
    x ∈ (F.filter keepEntry).map val ++ resetRoots F := by
  rw [←retained];exact transfer (List.Subset.refl _) (locate m u)

def retain (L : List (Nib × Mask)) := L.filter fun a => ext a.2 != 0
theorem retain_eq (h : L.map Prod.snd = (F.filter keepEntry).map edge) :
    (retain L).map Prod.snd = selected F := by
  have a : (retain L).map Prod.snd = (L.map Prod.snd).filter (fun x => ext x != 0) := by
    unfold retain;rw [List.filter_map];rfl
  rw [a,h,List.filter_map,List.filter_filter]
  have t : (fun g => ((fun x => ext x != 0) ∘ edge) g && keepEntry g) = extEntry := by
    funext g;rw [Bool.and_comm];exact keepSplit g
  rw [t];rfl

theorem retain_reads (L : List (Nib × Mask)) (i : Nat) (mi : i ∈ axes8) :
    TwoHoles.reads (atBit (retain L) i) = TwoHoles.reads (atBit L i) := by
  have t : (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD i :=
    List.all_eq_true.mp (by native_decide : axes8.all fun i =>
      (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD i) _ mi
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [readHead,retain,List.filter_cons]
    split
    · rw [readHead];unfold retain at ih;rw [ih]
    rename_i h
    have z : ext a.2 = 0 := by simpa using h
    have q := congrArg (fun x : Mask => x.getLsbD i) z
    simp [ext,t] at q
    rw [if_neg (by simp [q]),zeros];exact ih

/-- Cut the forest whenever an entry annihilates its extension, then keep
only nonzero edge labels on the three external stripes. -/
theorem resetRead (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = selected F ∧
      early F L ∧ D.length = resets F ∧ (∀ a ∈ D, link (resetRoots F) a.2) ∧
      (∀ i ∈ axes8, TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i)) ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  have f := cutForest (List.Subset.refl _) (circuitForest p.ok.1 (List.Subset.refl (base F)))
  rw [retained] at f
  obtain ⟨L,D,V,u,v,s,q,y,i,g,l,m⟩ := walkRead p (fun _ j => (List.mem_filter.mp j).1)
    f (fun t z => resetLocate t z) out (P:=collapse (resetRoots F)) coverage
  refine ⟨retain L,D,V,retain_eq u,fun _ j => v _ (List.mem_filter.mp j).1,s,?_,
    fun a b => (retain_reads L a b).trans (y a b),i,g,?_,m⟩
  · intro a j
    obtain ⟨x,h,b,w,e,t⟩ := q _ j
    exact ⟨x,collapse_sub _ h,b,collapse_sub _ w,e,t⟩
  exact List.Subset.trans (List.Sublist.map Prod.fst
    (show (retain L).Sublist L from List.filter_sublist)).subset l
end MC.Cut.Strip.Fold.Triad.Exterior
