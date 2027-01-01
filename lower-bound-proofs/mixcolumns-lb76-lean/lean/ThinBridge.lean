import Even50
import NoMix
import ThinProof

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Footprint
open Routes
open Triple (act quiet face faceVal faceQuiet)
open TwoGap (M)
open TwoGap.Shear (odd parity evens own isolated)


set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x y : Mask} {i j : Nat}
private theorem zeroLeft {n : Nat} (x : BitVec n) : 0 ^^^ x = x := BitVec.zero_xor
private theorem zeroRight {n : Nat} (x : BitVec n) : x ^^^ 0 = x := BitVec.xor_zero

/-- The nonzero even high-only labels are the allowed offsets. -/
private def offsets (F : List Gate) := (evens F).filter MC.ThinFace.yy.contains

private def thinHelpers (F : List Gate) (i j : Nat) :=
  (F.filter (own j)).map fun g => face i (val g)

private theorem faceActivity (x : Mask) :
    MC.ThinFace.active (face i x) = true ↔ nib i x ≠ 0 := by
  unfold MC.ThinFace.active face
  rw [bne_iff_ne]
  bv_decide

private theorem sideActive (s : Triple.Pair i j) (h : nib i x ≠ 0) : act x := by
  simp only [act,bne_iff_ne,stripe]
  unfold nib at h
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide

private theorem lowStart {v : MC.ThinFace.V} (m : v ∈ MC.Side.base) (a : MC.ThinFace.active v) :
    v ∈ MC.ThinFace.start (offsets F) := by
  have tab : ∀ x ∈ MC.Side.base, MC.ThinFace.active x → x ∈ ([1,2,4,8] : List MC.ThinFace.V) := by native_decide
  exact List.mem_append_left _ (tab _ m a)

/-- An even high-only operand is available in the smaller starting set. -/
private theorem vertical (p : Valid F) (s : Triple.Pair i j) (m : x ∈ wires F)
    (u : nib i x = 0) (v : nib j x = 0) (o : odd x = false)
    (n : face i x ≠ 0) : face i x ∈ MC.ThinFace.start (offsets F) := by
  have k : nib 7 x ≠ 0 := by
    intro z
    rw [face,u,z] at n
    exact n rfl
  have nz : Seventh.shape.key x ≠ 0 := by
    change key x ≠ 0
    unfold key stripe
    unfold nib at k
    bv_decide
  have lo : Seventh.shape.key x &&& (stripe 0 ||| stripe 3) = 0 := by
    change key x &&& _ = 0
    unfold key stripe
    unfold nib at u v
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have fresh : Seventh.shape.key x ∉ inputs.map Seventh.shape.key := by
    intro w
    obtain ⟨t,j,r⟩ := List.mem_map.mp w
    have tab : inputs.all (fun t => decide (key t ≠ 0 → key t &&& (stripe 0 ||| stripe 3) = 0 → odd (key t))) := by
      native_decide
    have a := of_decide_eq_true (List.all_eq_true.mp tab t j)
    change key t = key x at r
    rw [r,oddKey,o] at a
    exact Bool.false_ne_true (a nz lo)
  have a := TwoGap.Shear.label_of p m nz fresh lo
  have b : nib 7 x ∈ evens F := List.mem_filter.mpr ⟨a,by simp [show parity (nib 7 x) = false from o]⟩
  have c : nib 7 x ∈ MC.ThinFace.yy :=
    (show ∀ t : Nib, t ≠ 0 → parity t = false → t ∈ MC.ThinFace.yy by native_decide) _ k o
  have d : nib 7 x ∈ offsets F := List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr c⟩
  rw [face,u]
  exact List.mem_append_right _ (List.mem_map_of_mem d)

/-- A nonzero operand of an active result either has an active
    projection of its own or supplies an even high-only offset. -/
private theorem thinParent (p : Valid F) (e : ∀ x ∈ wires F, nib i x ≠ 0 → odd x = false)
    (s : Triple.Pair i j) (iso : isolated F i j) (mx : x ∈ wires F)
    (my : y ∈ wires F) (mz : x ^^^ y ∈ wires F) (nz : nib i (x ^^^ y) ≠ 0)
    (n : face i x ≠ 0)
    (ih : nib i x ≠ 0 → MC.ThinFace.Reach (MC.ThinFace.start (offsets F)) (thinHelpers F i j) (face i x)) :
    MC.ThinFace.Reach (MC.ThinFace.start (offsets F)) (thinHelpers F i j) (face i x) := by
  by_cases u : nib i x = 0
  · have q : nib i y ≠ 0 := by
      rw [nibXor,u,zeroLeft] at nz
      exact nz
    have v := iso _ mz nz
    rw [nibXor,iso _ my q,zeroRight] at v
    have hi := e _ my q
    have hj := e _ mz nz
    have even : odd x = false := by
      unfold odd parity nib at hi hj ⊢
      bv_decide
    exact .base (vertical p s mx u v even n)
  exact ih u

private theorem thinReach (p : Valid F) (e : ∀ x ∈ wires F, nib i x ≠ 0 → odd x = false)
    (s : Triple.Pair i j) (iso : isolated F i j) :
    ∀ t ∈ MC.ThinFace.T, MC.ThinFace.Reach (MC.ThinFace.start (offsets F)) (thinHelpers F i j) t := by
  have side : i = 0 ∨ i = 3 := s.imp And.left And.left
  intro t m
  have n : MC.ThinFace.active t := (show ∀ v ∈ MC.ThinFace.T, MC.ThinFace.active v by native_decide) _ m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp (Triple.faceTargets side m)
  let P (y : Mask) := nib i y ≠ 0 → MC.ThinFace.Reach (MC.ThinFace.start (offsets F)) (thinHelpers F i j) (face i y)
  suffices P x from this ((faceActivity _).mp n)
  apply ancestors (P := P) p.ok.1 _ _ (p.ok.2 _ k)
  · intro y w _ a
    exact .base (lowStart (Triple.faceInputs side (List.mem_map_of_mem w)) ((faceActivity _).mpr a))
  intro g mg l r a
  by_cases b : face i (val g) ∈ MC.Side.base
  · exact .base (lowStart b ((faceActivity _).mpr a))
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem mg)
  obtain ⟨ma,mb⟩ := Flow.parents p mg
  by_cases u : face i g.1 = 0
  · have z : nib i g.1 = 0 := by unfold face at u; bv_decide
    rw [val,nibXor,z,zeroLeft] at a
    rw [faceVal,u,zeroLeft]
    exact r a
  by_cases v : face i g.2 = 0
  · have z : nib i g.2 = 0 := by unfold face at v; bv_decide
    rw [val,nibXor,z,zeroRight] at a
    rw [faceVal,v,zeroRight]
    exact l a
  have left := thinParent p e s iso ma mb w a u l
  have right := thinParent p e s iso mb ma (by rw [BitVec.xor_comm]; exact w)
    (by rw [BitVec.xor_comm]; exact a) v r
  rw [faceVal]
  apply MC.ThinFace.Reach.step left right
  rw [← faceVal]
  by_cases d : face i (val g) ∈ MC.Side.targets
  · exact .inl d
  right
  have q : ¬ quiet g.1 := fun t => u (faceQuiet side t)
  have q' : ¬ quiet g.2 := fun t => v (faceQuiet side t)
  have live : Triple.live g := by simp [Triple.live,Triple.feed,q,q',sideActive s a]
  have aux : Triple.aux i g := by simp [Triple.aux,live,b,d]
  have nt : ¬ Triple.terminal g := fun t => Triple.disjoint i side t aux
  have mem : g ∈ F.filter (own j) := List.mem_filter.mpr
    ⟨mg,by simp [own,Triple.helper,live,nt,iso _ w a]⟩
  exact List.mem_map_of_mem mem

/-- The projected helpers on one isolated side all have nonzero low
    nibble. The finite single-face lower bound applies without padding. -/
theorem thinSixLocal (p : Valid F) (e : ∀ x ∈ wires F, nib i x ≠ 0 → odd x = false) (cap : (evens F).length ≤ 3)
    (s : Triple.Pair i j) (m : (M F i j).length = 0) : 6 ≤ (F.filter (own j)).length := by
  have good : ∀ t ∈ thinHelpers F i j, MC.ThinFace.active t := by
    intro t w
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp w
    obtain ⟨h,z⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp k).2
    have a : act (val g) := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have b := beq_iff_eq.mp z
    apply (faceActivity _).mpr
    simp only [act,stripe,bne_iff_ne] at a
    unfold nib at b ⊢
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have sub : offsets F ⊆ MC.ThinFace.yy := fun _ w => List.contains_iff_mem.mp (List.mem_filter.mp w).2
  have sz : (offsets F).length ≤ 3 := Nat.le_trans (List.length_filter_le _ _) cap
  have b := MC.ThinFace.six sub sz good (thinReach p e s (TwoGap.Shear.isolatedOf p s m))
  rwa [thinHelpers,List.length_map] at b

theorem thinSix (p : Valid F) (e : evenActive F) (cap : (evens F).length ≤ 3)
    (s : Triple.Pair i j) (m : (M F i j).length = 0) : 6 ≤ (F.filter (own j)).length :=
  thinSixLocal p (fun x w u => e x w (sideActive s u)) cap s m

theorem thinTwelve (p : Valid F) (e : evenActive F) (cap : (evens F).length ≤ 3)
    (m : (M F 0 3).length = 0) : 12 ≤ (F.filter Triple.helper).length := by
  have a : Triple.Pair 0 3 := .inl ⟨rfl,rfl⟩
  have b : Triple.Pair 3 0 := .inr ⟨rfl,rfl⟩
  have := TwoGap.Shear.size F a
  have := TwoGap.Shear.size F b
  have := thinSix p e cap a m
  have := thinSix p e cap b (by omega)
  omega

end
end MC.Cut.Strip.Fold.Triad.Exterior
