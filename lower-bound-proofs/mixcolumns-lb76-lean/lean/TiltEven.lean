import KeyShift
import ExactRepeat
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
open TwoGap.Shear (odd)
open Triple (act)
variable {K z w : Mask} {c : Mask → Bool}

/-- Every odd stripe-seven nibble is either a singleton or a triple.
Thus every inactive odd key has a representative free of stripes one
and two among the actual inputs and required outputs. -/
private theorem oddWitness (p : Valid F) (o : odd z) (t : ¬act z) :
    ∃ w ∈ wires F, key w = key z ∧ w &&& in12 = 0 := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have table : ∀ i : Nib, TwoGap.Shear.parity i → i ∈ ([1,2,4,8,14,13,11,7] : List Nib) := by native_decide
  have u : ([1,2,4,8,14,13,11,7] : List Nib) ⊆ S.map (nib 7) := by unfold S;native_decide
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧ w &&& in12 = 0)) := by
    unfold S
    native_decide
  obtain ⟨w,a,e⟩ := List.mem_map.mp (u (table _ o))
  obtain ⟨mw,v,f⟩ := of_decide_eq_true (List.all_eq_true.mp check _ a)
  refine ⟨w,mw.elim (List.mem_append_right _) (p.ok.2 _),?_,f⟩
  clear p a f mw o check u table S
  simp only [act,stripe,bne_iff_ne] at t v
  unfold nib at e
  unfold key stripe
  bv_decide

/-- On a key other than the repeated one, focused entries and unique
roots force agreement on stripes one and two. -/
private theorem agreeOff (p : Valid F) (n : effective F = 1) (h : focus F K)
    (a : x ∈ base F) (b : y ∈ base F) (e : key x = K) (s : key y = K) (ne : (x ^^^ y) &&& in12 ≠ 0)
    (mz : z ∈ wires F) (mw : w ∈ wires F) (kw : key w = key z)
    (away : key z ≠ K) (vis : key z ≠ 0) :
    (z ^^^ w) &&& in12 = 0 := by
  obtain ⟨u,mu,ku,vu⟩ := keyAncestor p.ok.1 mz (fun q => vis ((keyZero _).mp q))
  obtain ⟨v,mv,kv,vv⟩ := keyAncestor p.ok.1 mw (fun q => vis (kw.symm.trans ((keyZero _).mp q)))
  have uv : (u ^^^ v) &&& in12 = 0 := by
    apply Classical.byContradiction
    intro d
    have eq := (oneRepeat n a b (e.trans s.symm) ne mu mv (ku.trans (kv.trans kw).symm) d).1
    exact away (ku.symm.trans (eq.trans e))
  apply Classical.byContradiction
  intro bad
  obtain ⟨i,mi,l⟩ := someOn12 bad
  have no : ¬entryBit F (key z) i := by
    rintro ⟨g,mg,k,r⟩
    apply away
    exact k.symm.trans (h _ mg (fun zero => by
      have t := bitOn12 mi (edge g)
      simp [zero,r] at t))
  have j : z.getLsbD i = u.getLsbD i := Classical.byContradiction (fun d => no (vu _ d))
  have k : w.getLsbD i = v.getLsbD i :=
    Classical.byContradiction (fun d => no (kw ▸ vv i d))
  have bit := congrArg (fun m : Mask => m.getLsbD i) uv
  simp only [bitOn12 mi] at bit l
  rw [BitVec.getLsbD_xor,j,k,←BitVec.getLsbD_xor,bit] at l
  simp at l

theorem tiltEvenWire (p : Valid F) (n : effective F = 1) (h : focus F K)
    (a : x ∈ base F) (b : y ∈ base F) (e : key x = K) (s : key y = K) (ne : (x ^^^ y) &&& in12 ≠ 0)
    (even : ∀ z ∈ wires F, act z → odd z = false) (ke : odd K = false) (ch : Character c)
    (mz : z ∈ wires F) (t : act (tilt K c z)) : odd (tilt K c z) = false := by
  have eq : odd (tilt K c z) = odd z := by
    clear p n h a b e s ne even ch mz t
    unfold odd TwoGap.Shear.parity nib at ke
    unfold tilt odd TwoGap.Shear.parity nib key stripe
    bv_decide
  rw [eq]
  apply Classical.byContradiction
  intro d
  have o : odd z := by simpa using d
  have i : ¬act z := fun u => d (even z mz u)
  obtain ⟨w,mw,kw,zero⟩ := oddWitness p o i
  have away : key z ≠ K := by
    intro k
    rw [←k] at ke
    clear p n h a b e s ne even ch mz t i w mw kw zero eq d k
    unfold odd TwoGap.Shear.parity nib key stripe at ke
    unfold odd TwoGap.Shear.parity nib at o
    bv_decide
  have vis : key z ≠ 0 := by
    clear p n h a b e s ne even ch mz t i w mw kw zero eq d away ke
    unfold key stripe
    unfold odd TwoGap.Shear.parity nib at o
    bv_decide
  have f := ch.support _ (agreeOff p n h a b e s ne mz mw kw away vis)
  rw [ch.linear,ch.support _ zero,Bool.xor_false] at f
  rw [tilt,if_neg (by simp [f])] at t
  clear p n h a b e s ne even ch mz w mw kw zero eq d away ke o vis f
  simp only [act,bne_iff_ne,key,stripe] at i t
  bv_decide

theorem tiltEven (p : Valid F) (n : effective F = 1) (h : focus F K)
    (a : x ∈ base F) (b : y ∈ base F) (e : key x = K) (s : key y = K) (ne : (x ^^^ y) &&& in12 ≠ 0)
    (even : ∀ z ∈ wires F, act z → odd z = false) (ke : odd K = false) (ch : Character c) :
    ∀ g ∈ F.filter charged, act (tilt K c (val g)) → odd (tilt K c (val g)) = false := by
  intro g mg
  exact tiltEvenWire p n h a b e s ne even ke ch
    (tailVal (List.mem_map_of_mem (List.mem_filter.mp mg).1))
end MC.Cut.Strip.Fold.Triad.Exterior
