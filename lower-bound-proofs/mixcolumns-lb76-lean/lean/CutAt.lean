import CrossingCertificate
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
structure Conflict (F : List Gate) (x y : Mask) : Prop where
  left : x ∈ wires F
  right : y ∈ wires F
  ax : act x
  ay : act y
  zero : nib 0 x = nib 0 y
  three : nib 3 x = nib 3 y
  different : parity (nib 7 x ^^^ nib 7 y)

abbrev tally (F : List Gate) (C : Nib → Nib → Bool) :=
  (F.filter (tagged 0 3 C)).length

structure CutAt (F G : List Gate) (x : Mask) : Prop where
  valid : Valid G
  cost : (G.filter Triple.helper).length ≤ 10
  mono : ∀ C, tally G C ≤ tally F C
  strict : ∀ C, C (nib 0 x) (nib 3 x) → tally G C < tally F C

theorem cutAt (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (w : Conflict F x y) : ∃ G, CutAt F G x := by
  obtain ⟨mx,my,sx,sy,u,v,o⟩ := w
  let e := Triple.high (x ^^^ y)
  have he : Triple.high e = e := by unfold e Triple.high;bv_decide
  obtain ⟨G,q,t⟩ := through p he
  have mono : ∀ C, tally G C ≤ tally F C := fun C => by
    simpa using (throughTag he t C).length_le
  have strict : ∀ C : Nib → Nib → Bool, C (nib 0 x) (nib 3 x) → tally G C < tally F C := by
    intro C c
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
    · apply tagStrict p q he t _ my mx sy sx a b (by simp [←u,←v,c])
      simp only [move,a,if_true]
      unfold e Exterior.key Triple.high stripe
      unfold nib at u v
      bv_decide
  refine ⟨G,q,?_,mono,strict⟩
  let C : Nib → Nib → Bool := fun _ _ => true
  have a := splitTags F C
  have b := splitTags G C
  have c := mono (fun u v => !C u v)
  have d := strict C rfl
  unfold tally at c d
  omega

theorem CutAt.tallyBound (q : CutAt F G x) (n : (F.filter Triple.helper).length ≤ 11)
    (C : Nib → Nib → Bool) : tally F C ≤ tally G C + 1 ∧
    (C (nib 0 x) (nib 3 x) = false → tally F C = tally G C) := by
  have a := splitTags F C
  have b := splitTags G C
  have c := q.mono (fun u v => !C u v)
  have d := q.mono C
  have e := jointTen q.valid
  unfold tally at c d ⊢
  refine ⟨by omega,fun h => ?_⟩
  have f := q.strict (fun u v => !C u v) (by simp [h])
  unfold tally at f
  omega

def ownTag (j : Nat) (a b : Nib) := if j = 0 then a == 0 else b == 0

theorem ownTagEq (s : Triple.Pair i j) : tagged 0 3 (ownTag j) = own j := by
  funext g
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem ownTagMem (s : Triple.Pair i j) (x : Mask) :
    ownTag j (nib 0 x) (nib 3 x) = (nib j x == 0) := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl

theorem CutAt.mixed (q : CutAt F G x) (n : (F.filter Triple.helper).length ≤ 11)
    (s : Triple.Pair i j) : (M F i j).length ≤ (M G i j).length + 1 := by
  let C (a b : Nib) := if i = 0 then a != 0 && b != 0 else b != 0 && a != 0
  have e (L : List Gate) : tally L C = (M L i j).length := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold tally tagged M <;> simp [C,Bool.and_assoc]
  rw [←e,←e]
  exact (q.tallyBound n C).1

theorem manyMixed (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) : 5 ≤ (M F i j).length := by
  have a := fiveMixed p d n
  have e := size F s
  have f := size F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem outside (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j) :
    ∃ x y, Conflict F x y ∧ nib j x ≠ 0 := by
  obtain ⟨G,q,t,u,c,e⟩ := drop p s d n
  have a := size F s
  have b := size G s
  have l := manyMixed p d n s
  have ten := jointTen q
  have pos : 1 ≤ (M G i j).length := by omega
  obtain ⟨g,mg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  have h := threeOwn q s t mg
  obtain ⟨x,mx,y,my,sx,sy,r,v,o,k⟩ := pairEscapes p d (ownTag j)
    (by rw [ownTagEq s];omega)
  rw [ownTagMem s] at k
  exact ⟨x,y,⟨mx,my,sx,sy,r,v,o⟩,beq_eq_false_iff_ne.mp k⟩
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
