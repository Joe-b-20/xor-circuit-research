import SixSigns
import TightColumns
import PathMove
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

def in12 : Mask := stripe 1 ||| stripe 2
def touching1or2 (a : Nib × Mask) := a.2 &&& in12 != 0

def stageLabels (F G : List Gate) (L : List (Nib × Mask)) :=
  ∀ a ∈ L, a.2 ∈ wires G ∧ a.2 ∈ stage F ∧ touching1or2 a

theorem localHot (p : Valid F) (s : x ∈ stage F) (y : x &&& in12 ≠ 0) :
    x &&& in12 = x := by
  have z : x &&& stripe 1 ≠ 0 ∨ x &&& stripe 2 ≠ 0 := by unfold in12 at y;bv_decide
  unfold in12
  rcases z with q|q
  · have := Six.localPure p s 1 (by decide) q;bv_decide
  have := Six.localPure p s 2 (by decide) q;bv_decide

theorem hotParents (p : Valid F) (s : g ∈ F) (u : val g ∈ stage F) (d : val g &&& in12 ≠ 0) :
    g.1 ∈ stage F ∧ g.2 ∈ stage F ∧ g.1 &&& in12 ≠ 0 ∧ g.2 &&& in12 ≠ 0 := by
  obtain ⟨a,b⟩ := (stageInfo p.fr).2.2.2.1 _ s u
  obtain ⟨x,y⟩ := Core.inputsNonzero p.ok.1 p.fr s
  have t := localHot p u d
  unfold val at d t
  refine ⟨a,b,?_,?_⟩
  · intro z
    have h := localHot p b (by bv_decide);bv_decide
  intro z
  have h := localHot p a (by bv_decide);bv_decide

def pushBoth (g : Gate) (L : List (Nib × Mask)) :=
  (hit (val g) L,g.1)::(hit (val g) L,g.2)::Exterior.rest (val g) L

theorem pushEq (g : Gate) (k : Nib) (o : Exterior.single k) :
    subsum (pushBoth g L) k = subsum L k := by
  rw [Exterior.splitSub o (val g) L,pushBoth,Exterior.subsum_cons,Exterior.subsum_cons]
  conv => rhs; arg 1; arg 3; unfold val
  rw [Exterior.share,BitVec.xor_assoc]

theorem pushCount (m : val g ∈ L.map Prod.snd) (h : Exterior.known L U) :
    ∃ V : List Nib, Exterior.known (pushBoth g L) V ∧
      (pushBoth g L).length + V.length ≤ L.length + U.length + 1 := by
  have eq : (atX (val g) L).length + (Exterior.rest (val g) L).length = L.length := by
    clear m h
    unfold atX Exterior.rest
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons,List.filter_cons]
      cases v : a.2 == val g <;> simp only [bne,v,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.length_cons] at ih ⊢ <;> omega
  have pos : 0 < (atX (val g) L).length := by
    obtain ⟨a,u,v⟩ := List.mem_map.mp m
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨u,beq_iff_eq.mpr v⟩)
  have transfer (V) (s : U ⊆ V) (t : Exterior.cheap (hit (val g) L) V) : Exterior.known (pushBoth g L) V := by
    intro a w
    rcases List.mem_cons.mp w with rfl|w
    · exact t
    rcases List.mem_cons.mp w with rfl|w
    · exact t
    exact (h _ (List.mem_filter.mp w).1).imp_right (@s _)
  unfold pushBoth;rw [List.length_cons,List.length_cons]
  by_cases a : (atX (val g) L).length < 2
  · refine ⟨U,transfer U (List.Subset.refl _) ?_,by omega⟩
    rw [←Exterior.massHit]
    exact Exterior.smallCheap (fun _ j => h _ (List.mem_filter.mp j).1) a
  exact ⟨_,transfer (hit (val g) L :: U) (List.subset_cons_of_subset _ (List.Subset.refl _))
    (.inr List.mem_cons_self),by rw [List.length_cons];omega⟩

def stageBill (F G : List Gate) :=
  (G.filter (Joint.used (stage F) 1)).length + (G.filter (Joint.used (stage F) 2)).length

theorem traceStage (p : Valid F) (s : G ⊆ F) (wf : wellFormed G) (h : stageLabels F G L)
    (k : Exterior.known L U) :
    ∃ T V, (∀ a ∈ T, a.2 ∈ inputs) ∧ Exterior.known T V ∧ (∀ i, Exterior.single i → subsum T i = subsum L i) ∧
      T.length + V.length ≤ L.length + U.length + stageBill F G := by
  induction G generalizing L U with
  | nil => exact ⟨L,U,fun a m => (h a m).1,k,fun _ _ => rfl,Nat.le_refl _⟩
  | cons g G ih =>
    obtain ⟨sg,st⟩ := List.cons_subset.mp s
    obtain ⟨⟨pl,pr⟩,wt⟩ := wf_cons.mp wf
    have tail (a) (m : a ∈ L) (d : a.2 ≠ val g) :
        a.2 ∈ wires G ∧ a.2 ∈ stage F ∧ touching1or2 a := by
      obtain ⟨u,v,w⟩ := h a m
      exact ⟨(List.mem_cons.mp u).resolve_left d,v,w⟩
    by_cases m : val g ∈ L.map Prod.snd
    · obtain ⟨V,q,e⟩ := pushCount m k
      obtain ⟨a,u,b⟩ := List.mem_map.mp m
      have z : val g ∈ stage F := b ▸ (h _ u).2.1
      have y : val g &&& in12 ≠ 0 := by rw [←b];exact bne_iff_ne.mp (h _ u).2.2
      obtain ⟨l,r,x,w⟩ := hotParents p sg z y
      have tr : stageLabels F G (pushBoth g L) := by
        intro a v
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨pl,l,bne_iff_ne.mpr x⟩
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨pr,r,bne_iff_ne.mpr w⟩
        obtain ⟨j,f⟩ := List.mem_filter.mp v
        exact tail a j (bne_iff_ne.mp f)
      obtain ⟨T,D,A,B,C,Z⟩ := ih st wt tr q
      have b : stageBill F G + 1 ≤ stageBill F (g::G) := by
        unfold stageBill
        have j : Joint.used (stage F) 1 g ∨ Joint.used (stage F) 2 g := by
          simp [Joint.used,z];unfold in12 at y;bv_decide
        rw [List.filter_cons,List.filter_cons]
        grind only [List.length_cons]
      exact ⟨T,D,A,B,fun i o => (C _ o).trans (pushEq _ i o),by omega⟩
    have tr : stageLabels F G L :=
      fun a v => tail a v (fun e => m (List.mem_map.mpr ⟨a,v,e⟩))
    obtain ⟨T,V,A,B,C,D⟩ := ih st wt tr k
    have b : stageBill F G ≤ stageBill F (g::G) := by
      unfold stageBill;rw [List.filter_cons,List.filter_cons];grind only [List.length_cons]
    exact ⟨T,V,A,B,C,by omega⟩
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
