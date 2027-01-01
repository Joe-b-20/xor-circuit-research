import AxisSpread
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {i j : Nat} {x y : Mask}

/-- If at most four helpers are dedicated to the axis, an odd shear exists
    that identifies no pair on that axis. -/
theorem avoiding (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (h : (F.filter Triple.helper).length = 13)
    (hi : (F.filter (own j)).length ≤ 4) :
    ∃ e, Triple.high e = e ∧ odd e ∧ ∀ x y, Conflict F x y →
      nib 7 x ^^^ nib 7 y = nib 7 e → nib j x ≠ 0 := by
  have cap : (F.filter Exterior.charged).length ≤ 33 + Exterior.over F := by omega
  obtain ⟨x,m,y,n,a,b,u,v,o,k⟩ := pairEscapes p (by omega) (ownTag j) (by rwa [ownTagEq s])
  have r : Conflict F x y := ⟨m,n,a,b,u,v,o⟩
  rw [ownTagMem s] at k
  have nz : nib j x ≠ 0 := by intro h;simp [h] at k
  let e := Triple.high (x ^^^ y)
  have he : Triple.high e = e := by unfold e Triple.high;bv_decide
  have eq : nib 7 e = nib 7 x ^^^ nib 7 y := by unfold e nib Triple.high stripe;bv_decide
  refine ⟨e,he,by unfold odd;rw [eq];exact o,?_⟩
  intro z w t q
  rcases Exterior.uniqueConflict33 p.ok cap (distinctMixed p (by omega) (by omega)) t r (q.trans eq) with z0|z0
  · have l := z0.1
    unfold Exterior.key stripe at l
    unfold nib at nz ⊢
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have l := z0.1
  unfold Exterior.key stripe at l
  unfold nib at nz u v ⊢
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide

/-- The pure-helper count plus the rank of the mixed low labels cannot
    exceed six. Use a shear preserving the entire pure side. A larger
    sum would demand five helpers on the other side of the sheared circuit. -/
theorem axisSpan (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (hi : (P F i j).length ≤ 4) :
    ∃ V : List Nib, V.length + (P F i j).length ≤ 6 ∧
      ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V := by
  obtain ⟨e,he,o,no⟩ := avoiding p s c d h (by rwa [←compactOwn p s fixed])
  obtain ⟨G,q,n,_,keep⟩ := Exterior.tightShear p.ok (by omega) he o
  have t : Triple.Pair j i := s.symm.imp And.symm And.symm
  have b := shearFourAt33 p t c d l h fixed he q (by omega) keep
  have le := preservePure p s fixed he q keep (fun x y a u _ => no x y a u)
  have cost := pureLeOwn s G
  rw [P,List.length_map] at le
  apply Classical.byContradiction;intro bad
  have rank (V : List Nib) (cover : ∀ x ∈ wires G, nib j x ≠ 0 → nib i x ∈ nibSums V) :
      7 - (P F i j).length ≤ V.length := by
    apply Nat.le_of_not_gt
    intro low
    apply bad
    refine ⟨V,by omega,?_⟩
    intro g mg
    obtain ⟨u,k⟩ := List.mem_filter.mp mg
    have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).1
    have a := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).1).1
    have z := bne_iff_ne.mp (Bool.and_eq_true_iff.mp k).2
    have pair : nib i (move e (Exterior.key (val g))) = nib i (val g) ∧
        nib j (move e (Exterior.key (val g))) = nib j (val g) := by
      unfold nib move Exterior.key stripe
      unfold Triple.high stripe at he
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    rw [←pair.1]
    exact cover _ (keep _ (tailVal (List.mem_map_of_mem u)) a) (by rwa [pair.2])
  have lower := oppositeAtRank q s _ rank (by
    simp only [P,List.length_map] at le ⊢
    omega)
  omega

theorem reduceOwn (p : Valid F) (s : Triple.Pair i j) (a : Conflict F x y)
    (z : nib j x = 0)
    (V : List Nib) (cover : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    ∃ G, Valid G ∧ (P G i j).length < (F.filter (own j)).length ∧
      ∀ g ∈ M G i j, nib i (val g) ∈ nibSums V := by
  let e := Triple.high (x ^^^ y)
  have he : Triple.high e = e := by unfold e Triple.high;bv_decide
  obtain ⟨G,q,t⟩ := through p he
  refine ⟨G,q,?_,?_⟩
  · rw [P,List.length_map]
    apply Nat.lt_of_le_of_lt (pureLeOwn s G)
    rw [←ownTagEq s]
    have c : ownTag j (nib 0 x) (nib 3 x) := by rw [ownTagMem s,z];rfl
    obtain ⟨mx,my,sx,sy,u,v,o⟩ := a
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
  intro g mg
  obtain ⟨m,k⟩ := List.mem_filter.mp mg
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨w,d⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨f,r,rfl⟩ := List.mem_map.mp (t.subset (List.mem_filter.mpr ⟨m,w⟩))
  have l : nib i (val (imageOf e f)) = nib i (val f) ∧
      nib j (val (imageOf e f)) = nib j (val f) := by
    have coords := lowImage he f
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact coords
    exact coords.symm
  rw [l.1] at d ⊢
  rw [l.2] at v
  obtain ⟨m,h⟩ := List.mem_filter.mp r
  exact cover _ (List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨h,d⟩,v⟩⟩)

/-- Three or four pure helpers leave no slack in the side's rank.
    A pure conflict would permit deleting a helper without increasing rank. -/
theorem rigidAxis (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (lo : 3 ≤ (P F i j).length) (hi : (P F i j).length ≤ 4)
    (a : Conflict F x y) : nib j x ≠ 0 := by
  intro z
  obtain ⟨V,le,b⟩ := axisSpan p s c d l h fixed hi
  obtain ⟨G,q,n,k⟩ := reduceOwn p s a z V b
  rw [←compactOwn p s fixed] at n
  by_cases r : (P G i j).length = 3
  · have := threeMixedRank q s r V k
    omega
  by_cases r : (P G i j).length = 2
  · have := Slice.twoFull q s r V k
    omega
  have := lowRankPure q s V k
  omega

#print axioms rigidAxis
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
