import Through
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
theorem cutOutside (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (C : Nib → Nib → Bool) (size : (F.filter (tagged 0 3 C)).length ≤ 4) :
    ∃ G, Valid G ∧ (G.filter (tagged 0 3 (fun a b => !C a b))).length <
        (F.filter (tagged 0 3 (fun a b => !C a b))).length ∧
      ∀ D, (G.filter (tagged 0 3 D)).length ≤ (F.filter (tagged 0 3 D)).length := by
  obtain ⟨x,mx,y,my,sx,sy,u,v,o,c⟩ := pairEscapes p d C size
  let e := Triple.high (x ^^^ y)
  have he : Triple.high e = e := by unfold e Triple.high;bv_decide
  obtain ⟨G,q,t⟩ := through p he
  refine ⟨G,q,?_,fun D => by simpa using (throughTag he t D).length_le⟩
  have r : (odd x ∧ odd y = false) ∨ (odd y ∧ odd x = false) := by
    unfold odd parity
    unfold parity at o
    bv_decide
  rcases r with ⟨a,b⟩|⟨a,b⟩
  · apply tagStrict p q he t _ mx my sx sy a b (by simp [c])
    simp only [move,a,if_true]
    unfold e Exterior.key Triple.high stripe
    unfold nib at u v
    bv_decide
  · apply tagStrict p q he t _ my mx sy sx a b (by simp [←u,←v,c])
    simp only [move,a,if_true]
    unfold e Exterior.key Triple.high stripe
    unfold nib at u v
    bv_decide

theorem splitTags (F : List Gate) (C : Nib → Nib → Bool) :
    (F.filter (tagged 0 3 C)).length + (F.filter (tagged 0 3 (fun a b => !C a b))).length =
    (F.filter Triple.helper).length := by
  induction F with
  | nil => rfl
  | cons g F ih =>
    cases a : Triple.helper g <;> cases b : C (nib 0 (val g)) (nib 3 (val g)) <;>
      simp only [List.filter_cons,tagged,a,b] at * <;> simp at * <;> omega

theorem noFourOwn (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j)
    (lim : (M F 0 3).length ≤ 4) : (F.filter (own j)).length ≠ 4 := by
  intro bad
  let C (a b : Nib) := if j = 0 then a == 0 else b == 0
  have eq : tagged 0 3 C = own j := by
    funext g
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  obtain ⟨G,q,w,t⟩ := cutOutside p d C (by simp [eq,bad])
  have a := splitTags F C
  have b := splitTags G C
  have c := t C
  rw [eq] at a b c
  have h := jointTen q
  have v := t (fun a b => a != 0 && b != 0)
  have m : (M G 0 3).length ≤ (M F 0 3).length := by
    simpa only [M,tagged,Bool.and_assoc] using v
  have cost : (G.filter Triple.helper).length ≤ 10 := by omega
  have k := Shear.size G (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  have e := t (fun a _ => a == 0)
  have f := t (fun _ b => b == 0)
  change (G.filter (own 0)).length ≤ (F.filter (own 0)).length at e
  change (G.filter (own 3)).length ≤ (F.filter (own 3)).length at f
  have l := Shear.size F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  have mm := four p (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩) d n
  have pos : 1 ≤ (M G 0 3).length := by omega
  obtain ⟨g,mg⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  have mn : g ∈ M G i j := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mg
    · simp only [M,List.mem_filter,Bool.and_eq_true] at mg ⊢
      exact ⟨mg.1,⟨mg.2.1.1,mg.2.2⟩,mg.2.1.2⟩
  have := threeOwn q s cost mn
  omega

theorem fiveMixed (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (n : (F.filter Triple.helper).length ≤ 11) :
    5 ≤ (M F 0 3).length := by
  apply Nat.le_of_not_gt
  intro lim
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have s' : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have a := noFourOwn p d n s (by omega)
  have b := noFourOwn p d n s' (by omega)
  obtain ⟨G,q,t,u,c,e⟩ := drop p s d n
  have f := size F s
  have g := size G s
  have h := jointTen q
  have l := four p s d n
  have v := seven p
  have pos : 1 ≤ (M G 0 3).length := by omega
  obtain ⟨k,mk⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos pos)
  have mn : k ∈ M G 3 0 := by
    simp only [M,List.mem_filter,Bool.and_eq_true] at mk ⊢
    exact ⟨mk.1,⟨mk.2.1.1,mk.2.2⟩,mk.2.1.2⟩
  have := threeOwn q s t mk
  have := threeOwn q s' t mn
  omega
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
