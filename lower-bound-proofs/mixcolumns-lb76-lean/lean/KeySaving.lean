import KeyShift
import KeyChi
import RestoreKey
import TwoK
import Charge32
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
variable {K : Mask} {t : Nat} {c : Mask → Bool}

theorem chiCharacter (m : t ∈ axes 1) : Character (chi t) := by
  refine ⟨chiXor t,?_⟩
  intro x h
  simp [axes] at m
  unfold chi
  unfold in12 stripe at h
  rcases m with rfl|rfl|rfl|rfl <;> bv_decide

def erased (K : Mask) (c : Mask → Bool) (g : Gate) :=
  readsK K g && c (portK K g)

private theorem disjointCharges (K : Mask) (c : Mask → Bool) (g : Gate) :
    (if used K c g then 1 else 0) + (if erased K c g then 1 else 0) +
    (if charged g && key (val g) == K then 1 else 0) ≤ (if charged g then 1 else 0) := by
  by_cases n : charged g
  · by_cases k : key (val g) = K
    · have a : ¬quiet g.1 ∧ ¬quiet g.2 := by
        unfold charged incoming at n
        grind
      have l : key g.1 ≠ K := by
        intro e
        rw [val,keyAdd,e] at k
        exact a.2 ((keyZero _).mpr (by bv_decide))
      have r : key g.2 ≠ K := by
        intro e
        rw [val,keyAdd,e] at k
        exact a.1 ((keyZero _).mpr (by bv_decide))
      simp [used,erased,readsK,n,k,l,r]
    by_cases u : erased K c g
    · have a : used K c g = false := by
        have ⟨v,w⟩ := Bool.and_eq_true_iff.mp u
        by_cases j : key g.1 = K
        · rw [portK,if_pos j] at w
          simp [used,tilt,w,j]
        rw [portK,if_neg j] at w
        have r : key g.2 = K := by simpa [readsK,n,j] using v
        simp [used,tilt,w,r]
      simp [a,u,n,k]
    simp [u,n,k]
    split <;> decide
  simp [used,erased,readsK,n]

theorem countUsed (F : List Gate) (K : Mask) (c : Mask → Bool) :
    (F.filter (used K c)).length + (F.filter (erased K c)).length +
    (F.filter (fun g => charged g && key (val g) == K)).length ≤ (F.filter charged).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have a := disjointCharges K c g
    have z (q : Gate → Bool) : ((g::F).filter q).length =
        (F.filter q).length + (if q g then 1 else 0) := by rw [List.filter_cons];split <;> simp
    simp only [z]
    omega

def fixes (K : Mask) (c : Mask → Bool) (x : Mask) :=
  !quiet x && key x != K && tilt K c x != key x

theorem countFixes (O : Word) (K : Mask) (c : Mask → Bool) (n : K ≠ 0) :
    (O.filter (fixes K c)).length + ((O.filter (fun x => key x == K)).filter c).length ≤
    ((O.filter (fun x => !quiet x)).filter c).length := by
  induction O with
  | nil => simp
  | cons x O ih =>
    have a : key x = K → ¬quiet x := fun e q => n (e.symm.trans ((keyZero _).mp q))
    simp only [List.filter_filter] at ih
    by_cases e : key x = K
    · cases s : c x <;> simp [fixes,e,a e,s] <;> omega
    cases q : quiet x <;> cases s : c x <;>
      simp [List.filter_cons,fixes,e,q,s,tilt] <;> (try split) <;> simp_all <;> omega

theorem countPorts (F : List Gate) (K : Mask) (c : Mask → Bool) :
    ((keyReads F K).filter c).length = (F.filter (erased K c)).length +
        ((outputs.filter (fun x => key x == K)).filter c).length := by
  simp only [keyReads,List.filter_append,List.length_append,List.filter_map,
    List.filter_filter,List.length_map,Function.comp_def]
  have eq : erased K c = fun g => c (portK K g) && readsK K g := by funext g;exact Bool.and_comm _ _
  rw [eq]

theorem chargeRead (p : Valid F) (b : Character c) (h : focus F K) (n : K ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (e : key x = K) (q : key y = K) (ne : x ≠ y) :
    33 + ((keyReads F K).filter c).length ≤ (F.filter charged).length +
      ((outputs.filter fun x => !quiet x).filter c).length := by
  have m : x ∈ wires F := by
    exact (List.Sublist.append ((List.filter_sublist).map val) List.filter_sublist).subset mx
  obtain ⟨L,w,u,r,l⟩ := projectKey p b h m e n
  obtain ⟨G,v,j⟩ := restoreKey (f:=tilt K c) p w u (fun x m a =>
    ⟨r _ (p.ok.2 _ m) a,tiltPair _ _ _⟩)
  change (G.filter charged).length ≤ L.length + (outputs.filter (fixes K c)).length at j
  have := charge32 v
  have := countUsed F K c
  have := countFixes outputs K c n
  have := twoK mx my e q ne
  unfold bitCost at l
  rw [countPorts]
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
