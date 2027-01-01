import CutAt
import MixedCap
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
theorem CutAt.retain (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (w : Conflict F x y) (q : CutAt F G x) {a b : Nib}
    (na : a ≠ 0) (nb : b ≠ 0)
    (src : ∃ g ∈ M F 0 3, bothLow g = (a,b)) :
    ∃ g ∈ M G 0 3, bothLow g = (a,b) := by
  let C (u v : Nib) := decide ((u,v) = (a,b))
  have tag {L : List Gate} {g : Gate} (m : g ∈ M L 0 3) (k : bothLow g = (a,b)) :
      g ∈ L.filter (tagged 0 3 C) := by
    obtain ⟨mg,z⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp z).1).1,decide_eq_true k⟩⟩
  obtain ⟨cost,e⟩ := q.tallyBound n C
  have r : 1 ≤ tally G C := by
    by_cases h : (nib 0 x,nib 3 x) = (a,b)
    · obtain ⟨g,mg,h',mh,ne,u,v,_,_⟩ := mixedSourcePair p w.left w.right w.ax w.ay
        w.zero w.three w.different ((Prod.mk.inj h).1.symm ▸ na) ((Prod.mk.inj h).2.symm ▸ nb)
      have gt := tag mg (u.trans h)
      have ht := tag mh (v.trans h)
      have lo : 2 ≤ tally F C := subLen (xs:=[g,h']) (by simp [ne])
        (fun _ m => by rcases List.mem_cons.mp m with rfl|m;exact gt;rw [List.mem_singleton.mp m];exact ht)
      omega
    rw [←e (by simp only [C,decide_eq_false_iff_not,h,not_false_eq_true])]
    obtain ⟨g,mg,k⟩ := src
    exact List.length_pos_of_mem (tag mg k)
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos r
  obtain ⟨mg,z⟩ := List.mem_filter.mp m
  obtain ⟨hg,t⟩ := Bool.and_eq_true_iff.mp z
  have h : bothLow g = (a,b) := of_decide_eq_true t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨g,List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨hg,bne_iff_ne.mpr na⟩,bne_iff_ne.mpr nb⟩⟩,h⟩

theorem CutAt.keepNib (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (w : Conflict F x y) (q : CutAt F G x) (s : Triple.Pair i j)
    (m : g ∈ M F i j) : ∃ h ∈ M G i j, nib i (val h) = nib i (val g) := by
  have swap (L : List Gate) (g : Gate) : g ∈ M L i j ↔ g ∈ M L 0 3 := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp only [M,List.mem_filter,Bool.and_eq_true] <;> grind
  have a := (swap F g).mp m
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp a).2
  obtain ⟨h,mh,e⟩ := q.retain p n w (bne_iff_ne.mp (Bool.and_eq_true_iff.mp u).2)
    (bne_iff_ne.mp v) ⟨g,a,rfl⟩
  refine ⟨h,(swap G h).mpr mh,?_⟩
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (Prod.mk.inj e).1
  exact (Prod.mk.inj e).2

theorem stableDimension (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) :
    (F.filter (own j)).length ≤ 3 ∧
    ∃ V : List Nib, V.length + (F.filter (own j)).length ≤ 5 ∧
    ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V := by
  obtain ⟨x,y,w,e⟩ := outside p d n s
  obtain ⟨G,q⟩ := cutAt p n w
  have k := (q.tallyBound n (ownTag j)).2 (by rw [ownTagMem s];exact beq_eq_false_iff_ne.mpr e)
  unfold tally at k
  rw [ownTagEq s] at k
  have m := q.mixed n s
  have a := manyMixed p d n s
  have pos : 1 ≤ (M G i j).length := by omega
  obtain ⟨g,mg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  have t := q.cost
  have h := threeOwn q.valid s t mg
  obtain ⟨V,c,v⟩ := ownDim q.valid s
  refine ⟨by omega,V,by omega,?_⟩
  intro g mg
  obtain ⟨h,mh,b⟩ := q.keepNib p n w s mg
  obtain ⟨a,b'⟩ := List.mem_filter.mp mh
  rw [←b]
  exact v _ (tailVal (List.mem_map_of_mem a)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp b').2)
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
