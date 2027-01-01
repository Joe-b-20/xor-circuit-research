import AxisBudget
import PriceThirtyThree
import TwoAxisChrono

namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh (highOnly)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat} {x y : Mask} {a : Nib}

/-- Unless this shear collapses two pure wires, all pure helpers survive. -/
theorem preservePure {G : List Gate} {e : Mask} (p : Valid F) (s : Triple.Pair i j)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (he : Triple.high e = e) (q : Valid G)
    (keep : ∀ x ∈ wires F, act x → move e (Exterior.key x) ∈ wires G)
    (no : ∀ x y, Conflict F x y → nib 7 x ^^^ nib 7 y = nib 7 e →
      nib i x ≠ 0 → nib j x = 0 → False) :
    (P F i j).length ≤ (P G i j).length := by
  unfold Triple.high stripe at he
  let f (x : Mask) := face i (move e (Exterior.key x))
  have low (x : Mask) :
      nib i (move e (Exterior.key x)) = nib i x ∧ nib j (move e (Exterior.key x)) = nib j x := by
    unfold nib move Exterior.key stripe
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have inject {x y : Mask} (mx : x ∈ wires F) (my : y ∈ wires F)
      (nx : nib i x ≠ 0) (zx : nib j x = 0) (zy : nib j y = 0)
      (eq : f x = f y) : Exterior.key x = Exterior.key y := by
    have l := (low x).1
    have r := (low y).1
    unfold f face at eq
    have h : nib i x = nib i y := by bv_decide
    have z : nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    have ax : act x := by
      unfold act stripe
      unfold nib at nx
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    have ay : act y := by
      unfold act stripe
      unfold nib at nx h
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    apply Classical.byContradiction;intro ne
    have hi : nib 7 (move e (Exterior.key x)) = nib 7 (move e (Exterior.key y)) := by bv_decide
    have both : parity (nib 7 x ^^^ nib 7 y) ∧ nib 7 x ^^^ nib 7 y = nib 7 e := by
      unfold move odd parity nib Exterior.key stripe at hi
      unfold Exterior.key stripe at ne
      unfold nib at z
      unfold parity nib
      bv_decide
    exact no x y ⟨mx,my,ax,ay,z.1,z.2,both.1⟩ both.2 nx zx
  let L := (F.filter (pureHelper i j)).map val
  have info (x : Mask) (mx : x ∈ L) : x ∈ wires F ∧ act x ∧ nib i x ≠ 0 ∧ nib j x = 0 ∧
      Exterior.key x = x ∧ face i x ∉ MC.Side.base ++ MC.Side.targets := by
    obtain ⟨g,t,rfl⟩ := List.mem_map.mp mx
    obtain ⟨mg,k⟩ := List.mem_filter.mp t
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
    have nt : ¬Triple.terminal g := fun t => Triple.disjoint _ (s.imp And.left And.left) t u
    have l := (Bool.and_eq_true_iff.mp u).1
    have w := (Bool.and_eq_true_iff.mp l).1
    have z := beq_iff_eq.mp v
    have h : nib i (val g) ≠ 0 := by
      unfold act stripe at w
      unfold nib at z ⊢
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
    exact ⟨tailVal (List.mem_map_of_mem mg),w,h,z,
      fixed _ mg (by simp [Triple.helper,l,nt]),by simpa [Triple.aux,l] using u⟩
  have nd : L.Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (List.nodup_append.mp (wiresND p.fr)).1
  have inj : (L.map f).Nodup := by
    apply injMapND nd
    intro x mx y my eq
    obtain ⟨d,_,nx,zx,kx,_⟩ := info _ mx
    obtain ⟨r,_,_,zy,ky,_⟩ := info _ my
    exact kx.symm.trans ((inject d r nx zx zy eq).trans ky)
  have sub : L.map f ⊆ P G i j := by
    intro t mt
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mt
    obtain ⟨d,b,nx,zx,_,a⟩ := info _ mx
    have r := pureSet q s (keep x d b) ((low x).2.trans zx)
    apply (List.mem_append.mp r).resolve_left
    intro bad
    have tab : (MC.Side.base ++ MC.Side.targets).all fun t =>
        decide (t.extractLsb' 0 4 ≠ 0 →
          t ∈ ((inputs ++ outputs).filter (fun y => nib j y == 0 && !odd y)).map (face i)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    have q := (low x).1
    have nz : (f x).extractLsb' 0 4 ≠ 0 := by unfold f face;bv_decide
    obtain ⟨y,w,h⟩ := List.mem_map.mp (of_decide_eq_true (List.all_eq_true.mp tab _ bad) nz)
    obtain ⟨u,v⟩ := List.mem_filter.mp w
    have my : y ∈ wires F := (List.mem_append.mp u).elim
      (fun k => List.mem_append_right _ k) (p.ok.2 _)
    obtain ⟨zy,oy⟩ : nib j y = 0 ∧ odd y = false := by simpa using v
    have same (y : Mask) : face i (Exterior.key y) = face i y := by
      have u := keyNibs y
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold face <;> bv_decide
    have eq : f x = f y := by
      have e' : odd (Exterior.key y) = false := by unfold odd;rw [(keyNibs y).2.2];exact oy
      change face i y = f x at h
      rw [←h]
      simp [f,move,e',same]
    have k := inject d my nx zx zy eq
    apply a
    rw [←same x,k,same,h]
    exact bad
  have le := subLen inj sub
  rw [List.length_map] at le
  simpa only [P,L,List.length_map] using le

/-- At most five pure helpers survive on one axis after an odd shear. -/
theorem noConflictFive (p : Valid F) (s : Triple.Pair i j)
    (cap : (F.filter Exterior.charged).length ≤ 33 + Exterior.over F)
    (_d : (F.filter highOnly).length = 4) (_h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g)
    (no : ∀ x y, Conflict F x y → nib i x ≠ 0 → nib j x = 0 → False) :
    (P F i j).length ≤ 5 := by
  have he : Triple.high 0x80 = 0x80 := by native_decide
  obtain ⟨G,q,n,m,keep⟩ := Exterior.tightShear p.ok cap he (by native_decide)
  exact Nat.le_trans (preservePure p s fixed he q keep (fun x y c _ => no x y c))
    (pureAt28 q s (by omega) m)

private theorem fixedPairSide (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (s : Triple.Pair i j)
    (fixed : ∀ z ∈ wires F, nib i z ≠ 0 → nib j z ≠ 0 → nib i z = a)
    (n : (F.filter (own j)).length ≤ 6)
    (c : Conflict F x y) (u : nib i x ≠ 0) (z : nib j x = 0) : False := by
  have same : nib i x = nib i y ∧ nib j x = nib j y := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨c.zero,c.three⟩
    exact ⟨c.three,c.zero⟩
  have diff := c.different
  have either : (odd x ∧ odd y = false) ∨ (odd y ∧ odd x = false) := by
    unfold odd parity
    unfold parity at diff
    bv_decide
  have w := same.2.symm.trans z
  rcases either with ⟨ox,oy⟩ | ⟨oy,ox⟩
  · exact pairedImpossibleFixed p d s fixed n c.left c.right u same.1 ox oy z w
  exact pairedImpossibleFixed p d s fixed n c.right c.left (same.1 ▸ u) same.1.symm oy ox w z

theorem compactFixed {G : List Gate}
    (t : ((F.filter Exterior.charged).map val).Sublist
      (((G.filter Exterior.charged).map val).map Exterior.key)) :
    ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g := by
  intro g m hg
  have c : Exterior.charged g := by
    cases e : Exterior.charged g
    · rw [Exterior.charges g e] at hg;contradiction
    rfl
  obtain ⟨x,_,u⟩ := List.mem_map.mp (t.subset (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,c⟩)))
  rw [←u]
  unfold Exterior.key
  bv_decide

theorem mixedAtLeastTwo (p : Valid F) (s : Triple.Pair i j)
    (d : (F.filter highOnly).length ≤ 4) (h : (F.filter Triple.helper).length ≤ 13) :
    2 ≤ (M F i j).length := by
  suffices t : 2 ≤ (M F 0 3).length by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact t
    rw [swapMixed]
    exact t
  obtain ⟨x,m,a,b,y,n,c,e,ne⟩ := distinctMixed p d h
  have s : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  obtain ⟨g,u,_,k,l⟩ := fullMixed p s m a b
  obtain ⟨f,w,_,r,t⟩ := fullMixed p s n c e
  apply Nat.le_of_not_gt;intro bad
  have pos := List.length_pos_of_mem u
  obtain ⟨z,v⟩ := List.length_eq_one_iff.mp (show (M F 0 3).length = 1 by omega)
  rw [v] at u w
  have eq : g = f := (List.mem_singleton.mp u).trans (List.mem_singleton.mp w).symm
  exact ne (by unfold lowKey;rw [←k,←l,←r,←t,eq])

theorem compactAxisPair (p : Valid F) (s : Triple.Pair i j)
    (c : (F.filter Exterior.charged).length = 33) (d : (F.filter highOnly).length = 4)
    (l : (F.filter Triple.live).length = 29) (h : (F.filter Triple.helper).length = 13)
    (fixed : ∀ g ∈ F, Triple.helper g → Exterior.key (val g) = val g) :
    AxisPair F i j := by
  have m := mixedAtLeastTwo p s (by omega) (by omega)
  have upper := ownAtLive p s m
  obtain ⟨g,t⟩ := List.exists_mem_of_length_pos (show 0 < (M F i j).length by omega)
  obtain ⟨mg,w⟩ := List.mem_filter.mp t
  have a := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp w).1).2
  have b := bne_iff_ne.mp (Bool.and_eq_true_iff.mp w).2
  refine ⟨val g,tailVal (List.mem_map_of_mem mg),a,b,?_⟩
  apply Classical.byContradiction;intro bad
  have same (x : Mask) (mx : x ∈ wires F) (nx : nib i x ≠ 0) (nz : nib j x ≠ 0) :
      nib i x = nib i (val g) := by
    apply Classical.byContradiction;intro ne
    exact bad ⟨x,mx,nx,nz,Ne.symm ne⟩
  have old := fixedLowSix (e:=0) p s
    (fun _ v z o => .inl (noEven p (by omega) v z o)) same
  have small := noConflictFive p s (by omega) d h fixed
    (fun _ _ u => fixedPairSide p (by omega) s same (by omega) u)
  omega

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
