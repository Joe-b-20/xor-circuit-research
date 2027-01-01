import Retain
import LowRank
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
theorem ownLow (p : Valid F) (s : Triple.Pair i j) (V : List Nib)
    (cover : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    min (5 - (F.filter (own j)).length) 4 ≤ V.length := by
  have a := lowRankPure p s V cover
  have b := pureLeOwn s F
  rw [P,List.length_map] at a
  omega

theorem pureSingleton (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j)
    (w : Conflict F x y) (z : nib j x = 0) :
    (F.filter (own j)).length = 1 := by
  obtain ⟨_,V,t,v⟩ := stableDimension p d n s
  obtain ⟨G,q⟩ := cutAt p n w
  have a := q.strict (ownTag j) (by rw [ownTagMem s];exact beq_iff_eq.mpr z)
  unfold tally at a
  rw [ownTagEq s] at a
  have b := ownLow q.valid s V (by
    intro g m
    obtain ⟨mg,u⟩ := List.mem_filter.mp m
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp l
    let C (a b : Nib) := decide ((a,b) = bothLow g)
    have mem : g ∈ G.filter (tagged 0 3 C) :=
      List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true rfl⟩⟩
    have pos : 0 < tally F C := Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) (q.mono C)
    obtain ⟨f,mf⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨m',z'⟩ := List.mem_filter.mp mf
    obtain ⟨hf,zf⟩ := Bool.and_eq_true_iff.mp z'
    have e : bothLow f = bothLow g := of_decide_eq_true zf
    have e' : nib i (val f) = nib i (val g) ∧ nib j (val f) = nib j (val g) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Prod.mk.inj e
      exact And.symm (Prod.mk.inj e)
    rw [←e'.1]
    exact v f (List.mem_filter.mpr ⟨m',Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hf,by rw [e'.1];exact k⟩,by rw [e'.2];exact r⟩⟩))
  omega

theorem pureSignals (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) :
    ∃ L : List Nib, L.length ≤ (if (F.filter (own j)).length = 1 then 1 else 0) ∧
    ∀ x y, Conflict F x y → nib j x = 0 → nib 7 x ^^^ nib 7 y ∈ L := by
  by_cases one : (F.filter (own j)).length = 1
  · let T := (F.filter (own j)).map (fun g => residual (val g))
    have h : T.length = 1 := by simp only [T,List.length_map,one]
    have src (x) (m : x ∈ wires F) (u : act x) (z : nib j x = 0) : residual x ∈ 0 :: T := by
      by_cases k : residual x = 0
      · simp [k]
      obtain ⟨g,t,a,b,c⟩ := residualSource p m u k
      obtain ⟨mg,hg⟩ := List.mem_filter.mp t
      have e : nib j (val g) = 0 := by
        rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact b.trans z
        exact a.trans z
      have v : g ∈ F.filter (own j) :=
        List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨hg,beq_iff_eq.mpr e⟩⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨g,v,by simp [residual,a,b,c]⟩)
    refine ⟨crossDiff T,by rw [if_pos one];exact Nat.le_trans (pureCap T (by omega)) (by omega),?_⟩
    intro x y w z
    have y0 : nib j y = 0 := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact w.three.symm.trans z
      exact w.zero.symm.trans z
    have r : nib 7 x ^^^ nib 7 y = residual x ^^^ residual y := by
      unfold residual
      rw [w.zero,w.three]
      bv_decide
    have o := w.different
    rw [r] at o ⊢
    exact crossMem (src x w.left w.ax z) (src y w.right w.ay y0) o
  exact ⟨[],Nat.zero_le _,fun _ _ w z => (one (pureSingleton p d n s w z)).elim⟩

open MC.Bipolar (distinctKeys)

theorem combinedCap (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) :
    4*8 ≤ 4*(if (F.filter (own 3)).length = 1 then 1 else 0) +
      4*(if (F.filter (own 0)).length = 1 then 1 else 0) +
      ((M F 0 3).length - (distinctKeys bothLow (M F 0 3)).length + 1)^2 := by
  obtain ⟨A,a,f⟩ := pureSignals p d n (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  obtain ⟨B,b,g⟩ := pureSignals p d n (i:=3) (j:=0) (.inr ⟨rfl,rfl⟩)
  obtain ⟨C,c,h⟩ := keyedCap (M F 0 3) bothLow (fun u => nib 7 (val u))
  let T : List Nib := [1,2,4,8,7,11,13,14]
  have sub : T ⊆ A ++ B ++ C := by
    intro z m
    have o := List.all_eq_true.mp (by native_decide : T.all parity) z m
    obtain ⟨x,mx,y,my,u,v,i,j,rfl⟩ := eightPairs p d z o
    have w : Conflict F x y := ⟨mx,my,u,v,i,j,o⟩
    by_cases s : nib 3 x = 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (f x y w s))))
    by_cases t : nib 0 x = 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (g x y w t))))
    obtain ⟨k,mk,l,ml,_,e,r,a,b⟩ := mixedSourcePair p mx my u v i j o t s
    have q := h k mk l ml (e.trans r.symm)
    rw [a,b] at q
    exact List.mem_append.mpr (.inr (q o))
  have lo := subLen (by native_decide : T.Nodup) (fun _ e => sub e)
  rw [List.length_append,List.length_append] at lo
  change 8 ≤ _ at lo
  omega
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
