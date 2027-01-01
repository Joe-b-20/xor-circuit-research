import NoFourColumn
import EightSupply
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j : Nat} {x y z : Mask}

namespace Shear
open MC.Side (Val)
open MC.Bipolar (distinctKeys allPairs scored allCover)
variable {U : List (Nib × Nib)} {w : Val}

private theorem threeTable : ∀ a b c : Nib, ∀ T ∈ tests,
    4 ≤ (T.filter fun u => !(score4 [a,b,c] u)).length := by native_decide

private def pairTag (r : (Nib × Nib) × (Nib × Nib)) := r.1.1 ^^^ r.2.1

private theorem viaPair {u v : Nib × Nib} (m : u ∈ U) (n : v ∈ U) (e : u.2 = v.2)
    (h : u.1 ^^^ v.1 ≠ 0) : u.1 ^^^ v.1 ∈ (allPairs Prod.snd U).map pairTag := by
  have d : u ≠ v := by intro z;subst v;simp at h
  rcases allCover Prod.snd m n e d with a|a
  · exact List.mem_map.mpr ⟨_,a,rfl⟩
  exact List.mem_map.mpr ⟨_,a,BitVec.xor_comm _ _⟩

private theorem takeThree (nx : w ∉ MC.Side.base ++ MC.Side.targets) (nd : U.Nodup)
    (n : U.length ≤ 8) (s : 5 ≤ (distinctKeys Prod.snd U).length)
    (f : (distinctKeys Prod.fst U).length ≤ (distinctKeys Prod.snd U).length)
    (a : ∀ t ∈ needed w, scored Prod.fst Prod.snd U t)
    (j : Nib) (e : (MC.Bipolar.column U j).length = 3) : False := by
  obtain ⟨V,_,mem,k⟩ := MC.Bipolar.columnThree n s e
  obtain ⟨L,d,q,len,ht⟩ := MC.Bipolar.columnLabels nd j
  rw [e] at len
  obtain ⟨ndT,z,_,T,m,i⟩ := facts w nx
  have lower : 4 ≤ (T.filter fun t => !(score4 L t)).length := by
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, L = [a,b,c] := by
      match L with
      | [a,b,c] => exact ⟨_,_,_,rfl⟩
      | [] | [_] | [_,_] | _::_::_::_::_ => simp at len
    exact threeTable a b c _ m
  have nT : T.Nodup := by
    have r : twelveLabels.Nodup := by decide
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact r.filter _
  let W := (distinctKeys Prod.fst U).filter fun t => !L.contains t
  have limit : W.length + 3 ≤ (distinctKeys Prod.fst U).length := by
    have sub : L ⊆ (distinctKeys Prod.fst U).filter L.contains := fun _ r =>
      List.mem_filter.mpr ⟨q r,List.contains_iff_mem.mpr r⟩
    have y := subLen d sub
    have := (List.filter_append_perm L.contains (distinctKeys Prod.fst U)).length_eq
    rw [List.length_append] at this
    unfold W
    omega
  have upper : (T.filter fun t => !(score4 L t)) ⊆ W ++ (allPairs Prod.snd V).map pairTag := by
    intro t r
    obtain ⟨h,b⟩ := List.mem_filter.mp r
    have not : ¬score4 L t := by simpa only [Bool.not_eq_true',Bool.not_eq_true] using b
    apply List.mem_append.mpr
    rcases a t (i h) with ⟨u,l,rfl⟩|⟨u,l,v,o,c,rfl⟩
    · exact .inl (List.mem_filter.mpr ⟨MC.Bipolar.mem Prod.fst l,by
        have : ¬(L.contains u.1) := fun h => not (Bool.or_eq_true_iff.mpr (.inl h))
        cases v : L.contains u.1; rfl; exact (this v).elim⟩)
    by_cases y : u.2 = j
    · have p1 : u.1 ∈ L := (ht _).mpr (by rwa [←y])
      have p2 : v.1 ∈ L := (ht _).mpr (by rwa [←y,c])
      apply False.elim;apply not;apply Bool.or_eq_true_iff.mpr;right
      exact List.any_eq_true.mpr ⟨u.1,p1,by rw [show u.1 ^^^ (u.1 ^^^ v.1) = v.1 by bv_decide];
                                             exact List.contains_iff_mem.mpr p2⟩
    have t0 : u.1 ^^^ v.1 ≠ 0 := by intro x;exact z (x ▸ i h)
    exact .inr (viaPair ((mem _).mpr ⟨l,y⟩) ((mem _).mpr ⟨o,fun x => y (c.trans x)⟩) c t0)
  have h := subLen (nT.filter _) upper
  rw [List.length_append,List.length_map] at h
  have room := MC.Bipolar.columnRoom U j
  omega

theorem noSmallSide (nx : w ∉ MC.Side.base ++ MC.Side.targets)
    (l : 9 ≤ (needed w).length) (nd : U.Nodup) (n : U.length ≤ 8)
    (f : (distinctKeys Prod.fst U).length ≤ (distinctKeys Prod.snd U).length)
    (nz : ∀ u ∈ U, u.1 ≠ 0) (a : ∀ t ∈ needed w, scored Prod.fst Prod.snd U t)
    (b : ∀ t ∈ needed w, strongScore Prod.fst Prod.snd U t) : False := by
  obtain ⟨d,z,_⟩ := facts w nx
  have k : 5 ≤ (distinctKeys Prod.fst U).length := by
    apply Nat.le_of_not_gt;intro le;apply notFour nx _ (by exact Nat.le_of_lt_succ le)
    intro t r
    rcases a t r with ⟨u,h,rfl⟩|⟨u,h,v,q,_,rfl⟩
    · exact .inl (MC.Bipolar.mem Prod.fst h)
    exact .inr ⟨_,MC.Bipolar.mem Prod.fst h,_,MC.Bipolar.mem Prod.fst q,rfl⟩
  have s := Nat.le_trans k f
  have small (j : Nib) : (MC.Bipolar.column U j).length ≤ 2 := by
    have room := MC.Bipolar.columnRoom U j
    have top : (MC.Bipolar.column U j).length ≤ 3 := by
      by_cases r : (distinctKeys Prod.fst U).length ≤ 5
      · exact noFourColumn nx nd n s r nz a b j
      omega
    have diff : (MC.Bipolar.column U j).length ≠ 3 := fun h => takeThree nx nd n s f a j h
    omega
  have sub : needed w ⊆ distinctKeys Prod.fst U ++ (allPairs Prod.snd U).map pairTag := by
    intro t r
    apply List.mem_append.mpr
    rcases a t r with ⟨u,h,rfl⟩|⟨u,h,v,q,e,rfl⟩
    · exact .inl (MC.Bipolar.mem Prod.fst h)
    exact .inr (viaPair h q e (fun x => z (x ▸ r)))
  have := subLen d sub
  rw [List.length_append,List.length_map] at this
  have := MC.Bipolar.columnSmall small
  have := MC.Bipolar.length Prod.snd U
  omega

end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap

