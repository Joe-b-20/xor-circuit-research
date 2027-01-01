import NullityPrice
import NoSaturation
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}

/-- Under nullity at most two, three distinct changed equations
    cannot contain a mixed label unique to any one of them. -/
theorem noPrivate (p : Valid F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length + 2)
    (q : Pays F B M f) (r : Pays F B M g) (t : Pays F B M h) (ne : g ≠ h)
    (ma : a ∈ carriers F B M) (u : val a ∈ eqn f) :
    val a ∈ eqn g ∨ val a ∈ eqn h := by
  apply Classical.byContradiction; intro no
  have v : val a ∉ eqn g := fun z => no (.inl z)
  have z : val a ∉ eqn h := fun z => no (.inr z)
  obtain ⟨b,mb,gb,hb⟩ := privatePivot p w r.mem r.acrossCut r.changed r.result t.mem ne
  obtain ⟨c,mc,hc,gc⟩ := privatePivot p w t.mem t.acrossCut t.changed t.result r.mem (Ne.symm ne)
  have ab : a ≠ b := fun e => v (e.symm ▸ gb)
  have ac : a ≠ c := fun e => z (e.symm ▸ hc)
  have bc : b ≠ c := fun e => hb (e.symm ▸ hc)
  let D := fun j : Gate => decide (j ∉ [a,b,c])
  let L := (carriers F B M).filter D
  let S := L.map (ext M)
  have keep (j : Gate) (m : j ∈ carriers F B M) (d : j ≠ a) (e : j ≠ b) (k : j ≠ c) :
      ext M j ∈ sums S :=
    MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp [D,d,e,k]⟩))
  have ub : ext M b ∈ sums S := by
    apply r.pivot p w gb
    intro j m l d
    exact keep j m (fun e => v (e ▸ l)) d (fun e => gc (e ▸ l))
  have uc : ext M c ∈ sums S := by
    apply t.pivot p w hc
    intro j m l d
    exact keep j m (fun e => z (e ▸ l)) (fun e => hb (e ▸ l)) d
  have rest (j : Gate) (m : j ∈ carriers F B M) (d : j ≠ a) : ext M j ∈ sums S := by
    by_cases e : j = b
    · rw [e];exact ub
    by_cases k : j = c
    · rw [k];exact uc
    exact keep _ m d e k
  have ua : ext M a ∈ sums S := q.pivot p w u (fun j m _ => rest j m)
  have all : (carriers F B M).map (ext M) ⊆ sums S := by
    intro x i
    obtain ⟨j,m,rfl⟩ := List.mem_map.mp i
    by_cases d : j = a
    · rw [d];exact ua
    exact rest j m d
  have bnd := subLen nd (Innovations.included (s.trans (Innovations.included all)))
  rw [Innovations.sumsize, Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at bnd
  have len : S.length = ((carriers F B M).filter D).length := List.length_map _
  have e := (List.filter_append_perm D (carriers F B M)).length_eq
  rw [List.length_append] at e
  have d : 3 ≤ ((carriers F B M).filter (fun j => !D j)).length := by
    apply subLen (xs:=[a,b,c]) (by simp [ab,ac,bc])
    simp [D,ma,mb,mc]
  omega

/-- Two carrier labels shared between equations force equality. -/
theorem onlyCommon (p : Valid F) (q : Pays F B M f) (r : Pays F B M g) (ne : f ≠ g)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (i : val a ∈ eqn f) (j : val a ∈ eqn g) (k : val b ∈ eqn f) (l : val b ∈ eqn g) :
    a = b := by
  apply Classical.byContradiction;intro d
  exact ne (pairUnique p q.mem r.mem (mx ma).1 (mx mb).1
    (decide_eq_true ⟨d,i,k⟩) (decide_eq_true ⟨d,j,l⟩))

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
