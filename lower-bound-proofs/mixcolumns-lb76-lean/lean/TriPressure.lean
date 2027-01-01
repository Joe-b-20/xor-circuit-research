import TriDemand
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
def bridges (F : List Gate) (s : Nat) (D : Mask) :=
  F.filter fun g => decide (physical F s D (val g ^^^ D))

theorem Heavy.card (h : Heavy F s t u v X Y Z) (tp : t ∈ positions) (lx : localTo t X) :
    83 + (buyers F X).length ≤ F.length + (bridges F s (Y ^^^ Z)).length ∧
    83 + (buyers F X).length ≤ F.length + 11 := by
  obtain ⟨_,ne,f,L,nd,c,v1⟩ := h
  let k := shared s u v
  have sp := keyIn s u v
  have zero := other sp tp ne lx
  have sub : L ⊆ (bridges F s (Y ^^^ Z)).map (fun g => nib k (val g ^^^ (Y ^^^ Z))) := by
    intro a m
    obtain ⟨_,_,y,w,e⟩ := v1 a m
    have hw := w
    obtain ⟨_,g,mg,o,_⟩ := w
    have eq : val g ^^^ (Y ^^^ Z) = y := by bv_decide
    have it : g ∈ bridges F s (Y ^^^ Z) :=
      List.mem_filter.mpr ⟨mg,decide_eq_true (by rw [eq];exact hw)⟩
    refine List.mem_map.mpr ⟨g,it,?_⟩
    change nib k (val g ^^^ (Y ^^^ Z)) = a
    rw [eq]
    have n : nib k (project t X f y) = a := by
      rw [e];exact (show ∀ j ∈ positions, ∀ a : Nib, nib j (spread j a) = a by native_decide) _ sp a
    change nib k X = 0 at zero
    unfold project at n;split at n
    · rw [nibXor,zero] at n;bv_decide
    exact n
  have num := subLen nd sub
  rw [List.length_map] at num
  have bound : L ⊆ keys.filter (fun a => !atoms4.contains a) := by
    intro a m;exact List.mem_filter.mpr ⟨allKeys a,by simp [(v1 a m).1]⟩
  have n := subLen nd bound
  change L.length ≤ 11 at n
  omega

def Double (F : List Gate) (s : Nat) (a : Spot) :=
  arrivals F s = [a] ∧ Forked F s ∧ Portals.signal F a = val a.2 ∧
    a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F ∧ seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1

structure Cases (F : List Gate) (r s t : Nat) (X : Mask) : Prop where
  rich : Rich F ∨ F.length ≤ 76
  cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s
  nf : ¬Forked F r
  first : t ∈ positions
  x : localTo t X
  st : X ∈ stage F
  count : (arrivals F r).length = 2
  left : ∀ a ∈ arrivals F r, Portals.signal F a = X
  readers : 2 ≤ (buyers F X).length
  alternatives : (∃ a, Double F s a) ∨
    ((∀ a ∈ arrivals F s, Portals.signal F a ∈ stage F) ∧ (∃ w ∈ positions, Ripple.InStripe F s w) ∧
      ¬Forked F s ∧ ∃ a b c, arrivals F s = [a,b,c] ∧
        Portals.signal F a ^^^ Portals.signal F b ^^^ Portals.signal F c = 0) ∨
    ∃ Y ∈ stage F, ∀ a ∈ arrivals F s, Portals.signal F a = Y

def LastCase (F : List Gate) (s t : Nat) (X : Mask) :=
  ∃ a, Double F s a ∧ RankEdit.Pair.three F X a.2.1 a.2.2 ∧
    (∀ z, Foreign F z → z=X ∨ z=a.2.1 ∨ z=a.2.2) ∧
    (∀ j ∈ usesAt F a.2, j ≠ a.1 → rawIn F j a.2.1=0 ∧ rawIn F j a.2.2=0) ∧
    ∃ u ∈ positions, ∃ v ∈ positions, u ≠ v ∧ localTo u a.2.1 ∧ localTo v a.2.2 ∧
      (t ≠ 7 → Heavy F s t u v X a.2.1 a.2.2 ∧
        85 ≤ F.length + (bridges F s (val a.2)).length ∧
        83 + (buyers F X).length ≤ F.length + 11)

theorem lastCase (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (k : Cases F r s t X) (l : F.length ≤ 77) : LastCase F s t X := by
  rcases k.alternatives with ⟨a,h⟩|⟨pure,⟨w,wp,ins⟩,ng,law⟩|⟨Y,st,un⟩
  · have m : a ∈ arrivals F s := by rw [h.1];simp
    obtain ⟨b,f⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [k.count];decide)
    have fx : Foreign F X := (k.left _ f) ▸ RankEdit.Pair.stageForeign p f ((k.left _ f).symm ▸ k.st)
    obtain ⟨d,cov,no⟩ := RankEdit.Pair.doubleShape p ind k.st fx m (by
      intro j v mv
      rcases k.cov _ _ mv with e|e
      · exact .inr (k.left _ (e ▸ mv))
      exact .inl (List.mem_singleton.mp (h.1 ▸ (show v ∈ arrivals F s from e ▸ mv))))
    have hd := d
    obtain ⟨_,fy,fz,xy,nd⟩ := d
    obtain ⟨u,up,y⟩ := laneStage p h.2.2.2.1 fy.1
    obtain ⟨v,vp,z⟩ := laneStage p h.2.2.2.2.1 fz.1
    have diff : u ≠ v := by
      intro eq;subst v
      exact nonstage (arrival.mp m).2.1 (keepAll (arrival.mp m).1 h.2.2.2.1 h.2.2.2.2.1
        (laneOf up ((Ripple.oneSpace u).add y z)) p.ok.1 p.fr)
    refine ⟨a,h,hd,cov,no,u,up,v,vp,diff,y,z,?_⟩
    intro nl
    have data : DuoData F s t u v X a.2.1 a.2.2 := by
      refine ⟨p,k.first,up,vp,diff,nl,k.x,y,z,fx,fy,fz,xy,
        fun e => nd (.inr (.inl e.symm)),?_,?_⟩
      · intro j mj;rw [h.1] at mj;rw [List.mem_singleton.mp mj,h.2.2.1];rfl
      intro j ne q mq;exact k.left _ (((k.cov _ _ mq).resolve_right ne) ▸ mq)
    have press := data.demand floor l
    have qty := press.card k.first k.x
    have := k.readers
    exact ⟨press,by unfold val;omega,qty.2⟩
  · have z := triangle78 floor p ind (show Pattern F r s t w X from
      ⟨k.rich,k.cov,k.nf,ng,k.first,wp,k.x,k.st,k.count,k.left,ins,pure,law⟩)
    omega
  apply (RankEdit.Pair.noUniformPair p ind k.st st _).elim
  intro j a m
  rcases k.cov _ _ m with e|e
  · exact .inl (k.left _ (e ▸ m))
  exact .inr (un _ (e ▸ m))

end Triad
end
end MC.Cut.Strip.Fold
