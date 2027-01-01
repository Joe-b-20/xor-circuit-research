import CleanClose
import SeparateHelpers
import MixedCatalog
import FreeContact

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Footprint MC.Ports
open Routes
open Triple (act quiet face)
open Seventh (highOnly incoming)
open TwoGap (M)
open TwoGap.Shear (odd parity evens own)
open TwoHoles (aux2)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat}

private theorem firstConflict (p : Valid F) (o : ¬evenActive F) :
    ∃ x y, TwoGap.Shear.Conflict F x y := by
  apply Classical.byContradiction
  intro none
  apply o
  intro x w
  apply ancestors (P:=fun y => act y → odd y = false) p.ok.1 _ _ w
  · intro y v _ u
    have test : inputs.all fun a => decide (act a → odd a = false) := by native_decide
    exact of_decide_eq_true (List.all_eq_true.mp test _ v) u
  intro g m l r a
  obtain ⟨u,v⟩ := Flow.parents p m
  have k : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  by_cases h : odd (val g) = false
  · exact h
  exfalso
  apply none
  have pick : (act g.1 ∧ ¬act g.2) ∨ (act g.2 ∧ ¬act g.1) := by
    unfold odd parity nib at l r
    unfold odd parity nib val at h
    simp only [act,bne_iff_ne,val] at l r a ⊢
    bv_decide
  rcases pick with ⟨b,c⟩|⟨b,c⟩
  · have f := l b
    refine ⟨g.1,val g,u,k,b,a,?_,?_,?_⟩
    all_goals
      simp only [act,bne_iff_ne,stripe] at c
      unfold odd parity nib at f
      unfold odd parity nib val at h
      simp only [val,nib,parity]
      bv_decide
  have f := r b
  refine ⟨g.2,val g,v,k,b,a,?_,?_,?_⟩
  all_goals
    simp only [act,bne_iff_ne,stripe] at c
    unfold odd parity nib at f
    unfold odd parity nib val at h
    simp only [val,nib,parity]
    bv_decide

/-- With eleven helpers, any odd active value gives a ten-helper
    projection. Every mixed helper would retain its low label there. -/
theorem oddElevenSeparated (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (o : ¬evenActive F) : (M F 0 3).length = 0 := by
  obtain ⟨x,y,w⟩ := firstConflict p o
  obtain ⟨G,q⟩ := TwoGap.Shear.cutAt p n w
  have sep := helperSeparated q.valid q.cost
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos h
  obtain ⟨t,j,_⟩ := q.keepNib p n w (show Triple.Pair 0 3 from .inl ⟨rfl,rfl⟩) m
  have := List.length_pos_of_mem j
  omega

/-- In the original circuit, all active heights of a five-helper
    isolated side are even, by the optimal single-face catalogue. -/
private theorem isolatedBudget (p : Valid F) (cap : (evens F).length ≤ 3)
    (s : Triple.Pair i j) (m : (M F i j).length = 0) : 6 ≤ (F.filter (own j)).length := by
  apply Nat.le_of_not_gt
  intro low
  have iso := TwoGap.Shear.isolatedOf p s m
  have lim : (TwoGap.P F i j).length ≤ 5 := by
    rw [TwoGap.P,List.length_map]
    have := TwoGap.Shear.pureLeOwn s F
    omega
  have rev : Triple.Pair j i := s.symm.imp And.symm And.symm
  obtain ⟨H,mh,perm⟩ := MC.Side.Optimal.optimal lim (TwoGap.triangleReach p rev (by
    intro g mg a b c
    obtain ⟨l,r⟩ := Flow.parents p mg
    exact ⟨iso _ (List.mem_append_left _ (List.mem_map_of_mem mg)) a,iso _ l b,iso _ r c⟩))
  have even (x) (w : x ∈ wires F) (u : nib i x ≠ 0) : odd x = false := by
    have t := (perm.append_left (MC.Side.base ++ MC.Side.targets)).mem_iff.mp
      (TwoGap.Shear.pureSet p s w (iso _ w u))
    have tab : MC.Side.Optimal.table.all (fun L =>
        (MC.Side.base ++ MC.Side.targets ++ L).all (fun y =>
          y.extractLsb' 0 4 == 0 || !parity (y.extractLsb' 4 4))) := by native_decide
    have v := List.all_eq_true.mp (List.all_eq_true.mp tab _ mh) _ t
    simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
    unfold face parity at v
    unfold odd parity
    bv_decide
  exact Nat.not_le_of_lt low (thinSixLocal p even cap s m)

/-- The offset bound is imposed only on the original circuit. The
    shear is used solely for the separation conclusion. -/
theorem oddElevenHigh (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (o : ¬evenActive F) : 8 ≤ (F.filter highOnly).length := by
  apply Nat.le_of_not_gt
  intro h
  have := TwoGap.Shear.extra p
  have cap : (evens F).length ≤ 3 := by omega
  have m := oddElevenSeparated p n o
  have a : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have b : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have := TwoGap.Shear.size F a
  have := TwoGap.Shear.size F b
  have := isolatedBudget p cap a m
  have := isolatedBudget p cap b (by omega)
  omega


/-- For a submitted computation with odd active parity, either a
    compact projection still has an odd active value, or one additional
    distinct key of the submitted list was omitted. -/
theorem oddElevenSubmitted (ok : Computes F) (n : (F.filter Triple.helper).length ≤ 11)
    (o : ¬evenActive F) : over F + 35 ≤ (F.filter charged).length := by
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  obtain ⟨G,v,w,t⟩ := sub (show Valid H from ⟨h,c⟩)
  have inclG := t.trans (((s.filter charged).map val).map key)
  let Y := inputs.filter (fun x => !quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist)
      (MC.Dual.wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append inclG (List.Sublist.refl Y)).subset
  by_cases par : evenActive G
  · have cost := even34 v par
    apply Nat.le_of_not_gt
    intro small
    apply o
    intro x m u
    have mem : key x ∈ (base F).map key := rootOfVisible ok m (by simp [quiet,u])
    have kept : key x ∈ (G.filter charged).map val ++ Y := by
      apply Classical.byContradiction
      intro gone
      have q := countExcess (List.nodup_cons.mpr ⟨gone,nd⟩) (List.cons_subset.mpr ⟨mem,incl⟩)
      change (key x :: ((G.filter charged).map val ++ Y)).length + over F ≤
        ((F.filter charged).map val ++ Y).length at q
      simp only [List.length_cons,List.length_append,List.length_map] at q
      omega
    have wire : key x ∈ wires G :=
      (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist).subset kept
    rw [←oddKey]
    exact par _ wire (by rw [actKey]; exact u)
  have k : (G.filter Triple.helper).length ≤ 11 :=
    Nat.le_trans w (Nat.le_trans (s.filter _).length_le n)
  have lo : 11 ≤ (G.filter Triple.helper).length := by
    apply Nat.le_of_not_gt
    intro small
    exact par (fun _ m u => TwoGap.Shear.even v.ok (by omega) m u)
  have := oddElevenHigh v k par
  have := split_charge G
  have := Triple.extraCost G
  have := Triple.sixteen v
  have q := countExcess nd incl
  change ((G.filter charged).map val ++ Y).length + over F ≤
    ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

end
end MC.Cut.Strip.Fold.Triad.Exterior
