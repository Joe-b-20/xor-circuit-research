import OddRoot
import TwoPlane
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
open TwoGap.Shear (parity)
variable {K : Mask} {u : Nib} {a b c : Gate}

def twoOdd (F : List Gate) (K : Mask) :=
  ∃ x ∈ wires F, ∃ y ∈ wires F, key x = K ∧ key y = K ∧
    parity (nib 2 x) ∧ parity (nib 2 y) ∧ nib 2 x ≠ nib 2 y

private theorem oddDefault (h : ¬ twoOdd F K) :
    ∃ u, ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u := by
  by_cases e : ∃ y ∈ wires F, key y = K ∧ parity (nib 2 y)
  · obtain ⟨y,my,ky,o⟩ := e
    exact ⟨nib 2 y,fun x mx k j => Classical.byContradiction
      fun n => h ⟨x,mx,y,my,k,ky,j,o,n⟩⟩
  exact ⟨0,fun x mx k j => (e ⟨x,mx,k,j⟩).elim⟩

private theorem liveExit (p : Valid F) (ma : a ∈ exits2 F) (ka : key a.1 = K) : K ≠ 0 :=
  fun eq => (fromExit p ma).2.2.1 ((keyZero _).mpr (ka.trans eq))

private theorem rowNibbles (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (ne : val a ≠ val b) :
    nib 2 (val a) ≠ nib 2 (val b) := by
  have t : (primary (col 2)).all fun r => (primary (col 2)).all fun s =>
      decide (r ≠ s → nib 2 r ≠ nib 2 s) := by native_decide
  have v {g : Gate} (m : g ∈ exits2 F) : val g ∈ primary (col 2) :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t _ (v ma)) _ (v mb)) ne

/-- If the odd projection is unique, two distinct exits at the same
key force the XOR of their output nibbles to occur at the roots. -/
private theorem forcedPair (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (ka : key a.1 = K) (kb : key b.1 = K)
    (ne : val a ≠ val b)
    (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u) :
    ∃ x ∈ base F, ∃ y ∈ base F, key x = K ∧ key y = K ∧ (x ^^^ y) &&& in12 ≠ 0 ∧
      nib 2 ((x ^^^ y) &&& in12) = nib 2 (val a) ^^^ nib 2 (val b) := by
  have nz := liveExit p ma ka
  obtain ⟨x,mx,hx,ex⟩ := oddTripleOrigin p out (uniqueInput p out num z) nz one ma ka
  obtain ⟨y,my,hy,ey⟩ := oddTripleOrigin p out (uniqueInput p out num z) nz one mb kb
  have diff := rowNibbles ma mb ne
  have eq : nib 2 ((x ^^^ y) &&& in12) = nib 2 (val a) ^^^ nib 2 (val b) := by
    rw [ex,ey]
    unfold nib in12 stripe
    bv_decide
  refine ⟨x,mx,y,my,hx,hy,?_,eq⟩
  intro no
  apply diff
  rw [no] at eq
  have h : nib 2 0 = 0 := by decide
  rw [h] at eq
  bv_decide

private theorem oddStable (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) (ma : a ∈ exits2 F) (h : stableAt F (key a.1)) :
    twoOdd F (key a.1) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,one⟩ := oddDefault no
  obtain ⟨b,mb,c,mc,d,md,nd⟩ := completeRows out ma
  have same := noSoloStable p out num z ma mb mc md nd n (allAtStable p ma h)
  have bad {g : Gate} (m : g ∈ exits2 F) (j : val a ≠ val g) (k : key g.1 = key a.1) : False := by
    obtain ⟨x,mx,y,my,kx,ky,ne,_⟩ := forcedPair p out num z ma m rfl k j one
    exact ne (h _ mx _ my kx ky)
  simp at nd
  rcases same with e|e|e
  · exact bad mb nd.1.1 e
  · exact bad mc nd.1.2.1 e
  exact bad md nd.1.2.2 e

private theorem oddThreeAt (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (h : threeAt F K) : twoOdd F K := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,one⟩ := oddDefault no
  obtain ⟨a,ma,b,mb,c,mc,nd,ka,kb,kc,t,hK⟩ := h
  simp at nd
  have eq {g : Gate} (m : g ∈ exits2 F) (k : key g.1 = K) (ne : val a ≠ val g) :
      nib 2 t = nib 2 (val a) ^^^ nib 2 (val g) := by
    obtain ⟨x,mx,y,my,kx,ky,r,j⟩ := forcedPair p out num z ma m ka k ne one
    rw [hK x mx y my kx ky r] at j
    exact j
  have e := eq mb kb nd.1.1
  have f := eq mc kc nd.1.2
  have ne := rowNibbles mb mc nd.2
  exact ne (by bv_decide)

/-- The same key supporting all but the missing plane must offer
at least two distinct odd projections on stripe 2. -/
theorem twoOddPlane (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) : ∃ K : Mask, twoOdd F K ∧ ∃ u v : Nib, missingPlane F K u v := by
  rcases twoGroups p out num z n with ⟨J,_,same⟩|⟨a,ma,st⟩|⟨J,h⟩
  · refine ⟨J,?_,concentratedPlane p out n same⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨u,one⟩ := oddDefault no
    obtain ⟨a,ma,_⟩ := List.mem_map.mp (out (show row 2 ∈ _ by decide))
    have := oneOddEffective p out (uniqueInput p out num z) (liveExit p ma (same _ ma)) same one
    omega
  · obtain ⟨j,mj,r⟩ := stableSeven p out num z n ma st
    exact ⟨key a.1,oddStable p out num z n ma st,
      sixPlane ⟨j,mj,2,List.mem_cons_self,fun i m t _ => r i m t⟩⟩
  refine ⟨J,oddThreeAt p out num z h,sixPlane ?_⟩
  obtain ⟨a,ma,b,mb,c,mc,nd,ka,kb,kc,t,hK⟩ := h
  exact tripleSix p ma mb mc nd ka kb kc hK
end MC.Cut.Strip.Fold.Triad.Exterior
