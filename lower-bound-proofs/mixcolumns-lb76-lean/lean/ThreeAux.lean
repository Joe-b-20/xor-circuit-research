import ThreeDisagree
import UniqueInputs
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles

private theorem bitSingleton (i : Nat) (nd : (L.map Prod.snd).Nodup)
    (u : ∀ a ∈ L, a.2.getLsbD i → a.2 = MC.unit i) (ex : ∃ a ∈ L, a.2.getLsbD i) :
    TwoHoles.reads (atBit L i) ∈ L.map Prod.fst := by
  induction L with
  | nil => simp at ex
  | cons t L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    have v := fun a (h : a ∈ L) => u a (List.mem_cons_of_mem _ h)
    rw [TwoHoles.readHead,List.map_cons]
    by_cases b : t.2.getLsbD i
    · have e : atBit L i = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro a h w
        exact nd.1 (List.mem_map.mpr ⟨a,h,(v a h w).trans (u _ List.mem_cons_self b).symm⟩)
      rw [e,if_pos b,TwoHoles.reads,zerosR]
      exact List.mem_cons_self
    rw [if_neg b,zeros]
    obtain ⟨a,m,x⟩ := ex
    exact List.mem_cons_of_mem _ (ih nd.2 v ⟨a,(List.mem_cons.mp m).resolve_left
      (fun eq => b (eq ▸ x)),x⟩)

theorem exactReadsMemOf (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1) (eq : L.map Prod.snd = labels F)
    (i : Nat) (mi : i ∈ axes8) : TwoHoles.reads (atBit L i) ∈ L.map Prod.fst := by
  apply bitSingleton
  · rw [eq]
    exact srcND (safeLabels p out num).1
  · intro a j b
    exact inputBitOf p out num bad i mi (by rw [←eq];exact List.mem_map_of_mem j) b
  obtain ⟨a,j,b⟩ := forcedLabelBit p out eq i mi
  exact ⟨a,(List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp j).1).1).1,b⟩

theorem threeDisagreeOf (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1)
    {a b c : Gate} (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F)
    (ab : val a ≠ val b) (ac : val a ≠ val c) (bc : val b ≠ val c)
    (h : ∀ g ∈ [a,b,c], ∀ x ∈ base F, ∀ y ∈ base F, key x = key g.1 → key y = key g.1 →
        (x ^^^ y) &&& TwoHoles.in12 = 0) : False := by
  exact threeDisagreeIf p (fun _ eq i mi => exactReadsMemOf p out num bad eq i
    (List.mem_append.mpr (.inr mi))) ma mb mc ab ac bc h

#print axioms threeDisagreeOf
end MC.Cut.Strip.Fold.Triad.Exterior
