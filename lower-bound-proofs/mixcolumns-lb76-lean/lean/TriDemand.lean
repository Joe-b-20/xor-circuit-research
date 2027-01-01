import TriTraffic
import TriSupply
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

variable {u v : Nat}
def buyers (F : List Gate) (X : Mask) :=
  F.filter fun g => decide (val g ∉ stage F ∧ (g.1 = X ∨ g.2 = X))

theorem buyerCost (kill : ρ X = 0) :
    (buyers F X).length ≤ (F.filter (freeMap F ρ)).length := by
  apply Flow.countMono
  intro g k
  obtain ⟨n,d⟩ := of_decide_eq_true k
  refine decide_eq_true ⟨n,?_⟩
  rcases d with h|h
  · exact .inl (h.symm ▸ kill)
  exact .inr (.inl (h.symm ▸ kill))

def Heavy (F : List Gate) (s t u v : Nat) (X Y Z : Mask) :=
  options s u v ∧ shared s u v ≠ t ∧ ∃ (f : Nib) (L : List Nib),
    L.Nodup ∧ 83 + (buyers F X).length ≤ F.length + L.length ∧
    ∀ a ∈ L, a ∉ atoms4 ∧ spread (shared s u v) a ∉ stage F ∧ ∃ y, physical F s (Y ^^^ Z) y ∧
      project t X f y = spread (shared s u v) a

theorem DuoData.demand (d : DuoData F s t u v X Y Z) (floor : Floor88)
    (len : F.length ≤ 77) : Heavy F s t u v X Y Z := by
  let k := shared s u v
  have ks := keyIn s u v
  obtain ⟨f,dotx,P,b,tx,img,global,c⟩ :=
    five d.ok d.tp d.lx (RankEdit.Pair.present d.ok d.fx) d.fx.1
  let σ := project t X f
  have l : Lin σ := linearProj d.tp d.lx f
  have kill : σ X = 0 := by simp [σ,project,dotx]
  have pr := price t d.tp d.nl (nib t X) f global
  rw [spreadEq d.tp d.lx] at pr
  change bill σ ≤ 5 at pr
  have delta : Delta P σ := by
    intro x;unfold σ project;split
    · rw [show x ^^^ X ^^^ x = X by bv_decide];exact tx
    rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self
  let U := fun a : Nib => splitUse F s σ (spread k a) ∧ spread k a ∉ top P
  let L := requests (setOfNibs U)
  have no (a) (h : U a) : a ∉ atoms4 := by
    intro r;apply h.2
    exact inputTop b ((show ∀ i ∈ positions, ∀ v ∈ atoms4, spread i v ∈ (0:Mask)::inputs
      by native_decide) k ks a r)
  obtain ⟨Q,e,inc,get,cost⟩ := supplies b ks (noAtoms U no)
  change Bundle.totalCost Q ≤ Bundle.totalCost P + max 6 L.length at cost
  have border : Border F σ Q := by
    intro g mg ng i a x side n h neq
    obtain ⟨m,m'⟩ := parents d.ok mg
    obtain ⟨z,z'⟩ := d.ok.closed _ mg _ a.1 a.2.1
    have mx : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
    have ux : usedAt F i x := by rcases side with rfl|rfl <;> assumption
    have eq : block i = s := by
      apply Classical.byContradiction;intro nk
      apply neq;apply l.fit d.ok _ a.1 rfl mx n ux
      intro w mw;rw [d.others _ nk _ mw,kill]
    have m1 : splitUse F s σ (seeAt i (σ x)) := ⟨_,a.1,eq,_,mx,n,ux,h,neq,rfl⟩
    by_cases v : seeAt i (σ x) ∈ top P
    · exact inc v
    have loc := (d.cross kill m1 (fun w => v (w.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))).2.1
    have w := spreadEq ks loc
    have j := get _ ((inSet U _).mpr (show U (nib k (seeAt i (σ x))) by
      unfold U;change spread k (nib k (seeAt i (σ x))) = _ at w;rw [w];exact ⟨m1,v⟩))
    exact w ▸ j
  have save := save1 d.ok d.fx kill
  let n := max 6 L.length + 5 - (F.filter (freeMap F σ)).length
  have al := d.aligned l kill
  obtain ⟨R,ok,r⟩ := account (N:=n) d.ok l e (fun _ m => inc (img _ m)) al border
    (single (ρ:=σ) (fun x => inc (delta x))) (by unfold n;omega)
  have fl := floor ok
  have cnt := buyerCost (F:=F) kill
  have low : 7 ≤ L.length ∧ 83 + (buyers F X).length ≤ F.length + L.length := by
    unfold n at r;omega
  have all (a) (h : U a) : options s u v ∧
      ∃ y, physical F s (Y ^^^ Z) y ∧ σ y = spread k a := by
    obtain ⟨o,_,y,r1,r2⟩ := d.cross kill h.1 (fun e => h.2 (e.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))
    refine ⟨o,y,r2 ?_,r1⟩
    intro m;apply h.2
    rw [←r1]
    rcases List.mem_cons.mp m with z|m
    · change σ y ∈ top P;rw [z,l.zero];exact List.mem_cons_self
    exact img _ m
  have neq : k ≠ t := by
    intro eq
    have small : L.length ≤ 6 := by
      apply sixOnly U no global
      intro a h
      obtain ⟨_,y,_,w⟩ := all a h
      rw [eq] at w
      have v1 : nib t (σ y) = a := by
        rw [w];exact (show ∀ i ∈ positions, ∀ a : Nib, nib i (spread i a) = a by native_decide) t d.tp a
      rw [←v1];unfold σ project;split
      · rw [nibXor];unfold dot at *;bv_decide
      next e => exact Bool.eq_false_iff.mpr e
    omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0 < L.length by omega)
  refine ⟨(all _ ((inSet U _).mp ha)).1,neq,f,L,(show keys.Nodup by decide).filter _,low.2,?_⟩
  intro a ha;have h := (inSet U a).mp ha
  refine ⟨no _ h,?_,(all _ h).2⟩
  intro m
  have loc := (show ∀ i ∈ positions, ∀ u : Nib, spread i u &&& stripe i = spread i u
    by native_decide) _ ks a
  have y := img _ m
  rw [off (other d.tp ks (Ne.symm neq) loc)] at y
  exact h.2 y

end Triad
end
end MC.Cut.Strip.Fold
