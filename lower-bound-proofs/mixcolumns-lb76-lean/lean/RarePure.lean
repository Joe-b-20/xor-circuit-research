import KeyFloor
import OddShape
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
open MC.Bipolar (distinctKeys)

theorem CutAt.keyBack (q : CutAt F G x) (g : Gate) (m : g ∈ M G 0 3) :
    bothLow g ∈ mixKeys F := by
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
  obtain ⟨a,b⟩ := Prod.mk.inj e
  rw [←e]
  exact MC.Bipolar.mem _ (List.mem_filter.mpr ⟨m',Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨hf,by rw [a];exact k⟩,by rw [b];exact r⟩⟩)

theorem projectedRoom (p : Valid F) (d : (F.filter highOnly).length ≤ 5)
    (n : (F.filter Triple.helper).length ≤ 11) (_w : Conflict F x y) (q : CutAt F G x) :
    9 ≤ (G.filter (own 3)).length + (G.filter (own 0)).length + (mixKeys F).length := by
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have a := fourOddMixed p (by omega) n
  have b := q.mixed n s
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (M G 0 3).length by omega)
  have r : g ∈ M G 3 0 := by
    simp only [M,List.mem_filter,Bool.and_eq_true] at m ⊢
    exact ⟨m.1,⟨m.2.1.1,m.2.2⟩,m.2.1.2⟩
  have k := keyFloor q.valid (threeOwn q.valid s q.cost m) (threeOwn q.valid t q.cost r)
  have sub : mixKeys G ⊆ mixKeys F := by
    intro z e
    obtain ⟨g,m,rfl⟩ := (MC.Bipolar.spec _ _ _).mp e
    exact q.keyBack g m
  exact Nat.le_trans k (Nat.add_le_add_left (subLen (MC.Bipolar.nodup _ _) sub) _)

def hasPair (F : List Gate) (j : Nat) := ∃ x y, Conflict F x y ∧ nib j x = 0

theorem consumed (p : Valid F) (d : (F.filter highOnly).length ≤ 5)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) (e : hasPair F j) :
    (M F 0 3).length ≤ (mixKeys F).length + 1 := by
  obtain ⟨x,y,w,z⟩ := e
  obtain ⟨G,q⟩ := cutAt p n w
  have k := projectedRoom p d n w q
  have c := q.strict (ownTag j) (by rw [ownTagMem s];exact beq_iff_eq.mpr z)
  have u := q.mono (ownTag i)
  unfold tally at c u
  rw [ownTagEq s] at c
  rw [ownTagEq (i:=j) (j:=i) (s.symm.imp And.symm And.symm)] at u
  have := size F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem rarePure (p : Valid F) (alt : ∃ u v, Conflict F u v ∧ nib j u ≠ 0)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j)
    (w : Conflict F x y) (z : nib j x = 0) :
    (F.filter (own j)).length = 1 := by
  obtain ⟨u,v',alt,h⟩ := alt
  obtain ⟨H,r⟩ := cutAt p n alt
  obtain ⟨V,t',b⟩ := ownDim r.valid s
  have eq := (r.tallyBound n (ownTag j)).2
    (by rw [ownTagMem s];exact beq_eq_false_iff_ne.mpr h)
  unfold tally at eq
  rw [ownTagEq s] at eq
  have t : V.length + (F.filter (own j)).length ≤ 5 := by have := r.cost;omega
  have v (g) (m : g ∈ M F i j) : nib i (val g) ∈ nibSums V := by
    obtain ⟨h,mh,k⟩ := r.keepNib p n alt s m
    obtain ⟨a,z'⟩ := List.mem_filter.mp mh
    rw [←k]
    exact b _ (tailVal (List.mem_map_of_mem a)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp z').2)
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

end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
