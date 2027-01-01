import PureOdd
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh

private theorem ownAtLeastFive (p : Valid F) (s : Triple.Pair i j) (iso : isolated F i j) :
    5 ≤ (F.filter (own j)).length := by
  have line : simple F i j := fun _ m _ _ h v _ _ => (v (iso _ m h)).elim
  exact Nat.le_trans (pureFive p s line) (pureLeOwn s _)

/-- Every odd difference on an isolated side lowers its helper count
    without introducing any mixed helper. -/
theorem isolatedShift (p : Valid F) (s : Triple.Pair i j)
    (m : (M F i j).length = 0) {a : Nib} (pa : pairedOn F i a) :
    ∃ G e, Valid G ∧ nib 7 e = a ∧
      (G.filter Triple.helper).Sublist ((F.filter Triple.helper).map (imageOf e)) ∧
      (M G i j).length = 0 ∧ 5 ≤ (G.filter (own j)).length ∧
      (G.filter (own j)).length < (F.filter (own j)).length := by
  obtain ⟨x,y,w,nx,rfl⟩ := pa
  have j0 := isolatedOf p s m _ w.left nx
  obtain ⟨mx,my,sx,sy,u,v,o⟩ := w
  let e := Triple.high (x ^^^ y)
  have he : Triple.high e = e := by unfold e Triple.high;bv_decide
  obtain ⟨G,q,t⟩ := through p he
  have te : nib 7 e = nib 7 x ^^^ nib 7 y := by unfold e nib Triple.high stripe;bv_decide
  let C (a b : Nib) := if i = 0 then a != 0 && b != 0 else b != 0 && a != 0
  have eq (L : List Gate) : (L.filter (tagged 0 3 C)).length = (M L i j).length := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold tagged M <;> simp [C,Bool.and_assoc]
  have mg := (throughTag he t C).length_le
  rw [List.length_map,eq,eq,m] at mg
  have zz : (M G i j).length = 0 := by omega
  refine ⟨G,e,q,te,t,zz,ownAtLeastFive q s (isolatedOf q s zz),?_⟩
  have c : ownTag j (nib 0 x) (nib 3 x) := by rw [ownTagMem s,j0];rfl
  rw [←ownTagEq s]
  have r : (odd x ∧ odd y = false) ∨ (odd y ∧ odd x = false) := by
    unfold odd parity
    unfold parity at o
    bv_decide
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · apply tagStrict p q he t _ mx my sx sy a b c
    simp only [move,a,if_true]
    unfold e Exterior.key Triple.high stripe
    unfold nib at u v
    bv_decide
  apply tagStrict p q he t _ my mx sy sx a b (by simp [←u,←v,c])
  simp only [move,a,if_true]
  unfold e Exterior.key Triple.high stripe
  unfold nib at u v
  bv_decide

theorem isolatedSix (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (s : Triple.Pair i j) (m : (M F i j).length = 0) :
    6 ≤ (F.filter (own j)).length := by
  obtain ⟨a,pa⟩ := isolatedPair p d s (isolatedOf p s m)
  obtain ⟨G,e,q,_,_,_,l,r⟩ := isolatedShift p s m pa
  omega

theorem noMixTwelve (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (m : (M F 0 3).length = 0) :
    6 ≤ (F.filter (own 0)).length ∧ 6 ≤ (F.filter (own 3)).length ∧
      12 ≤ (F.filter Triple.helper).length := by
  have a : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have b : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have h := size F a
  have k := size F b
  have x := isolatedSix p d a m
  have y := isolatedSix p d b (by omega)
  exact ⟨y,x,by omega⟩

theorem oddMixed (p : Valid F) (d : (F.filter highOnly).length ≤ 6)
    (n : (F.filter Triple.helper).length ≤ 11) : 1 ≤ (M F 0 3).length := by
  by_cases z : (M F 0 3).length = 0
  · have := (noMixTwelve p d z).2.2
    omega
  omega

#print axioms oddMixed
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
