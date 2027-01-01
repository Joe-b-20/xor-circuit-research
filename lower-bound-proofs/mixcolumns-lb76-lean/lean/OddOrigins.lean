import Even50
import ParityFan
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
variable {K : Mask}

def oddHot (g : Gate) := heated g && odd2 (val g)

theorem splitHot (F : List Gate) :
    (F.filter heated).length = (F.filter oddHot).length + (F.filter evenHot).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    cases i : heated g <;> cases o : odd2 (val g) <;>
      simp [oddHot,evenHot,i,o,ih] <;> omega

theorem oddOrigins (p : Valid F) (h : focus F K)
    (zero : ∀ x ∈ keyReads F K, odd2 x = false)
    (m : x ∈ wires F) (v : ¬quiet x) (d : odd2 x) :
    key x = K ∧ ∃ g ∈ F.filter oddHot, nib 2 x = nib 2 (val g) := by
  revert v d
  apply ancestors (P:=fun y => ¬quiet y → odd2 y →
    key y = K ∧ ∃ g ∈ F.filter oddHot, nib 2 y = nib 2 (val g)) p.ok.1 _ _ m
  · intro y u _ v d
    have t : inputs.all (fun y => quiet y || !odd2 y) := by native_decide
    have := List.all_eq_true.mp t _ u
    simp [v,d] at this
  intro g mg a b nv dg
  by_cases u : incoming g
  · obtain ⟨e,t,q⟩ := edgeData u
    by_cases z : edge g &&& in12 ≠ 0
    · have i := h g (List.mem_filter.mpr ⟨mg,u⟩) z
      refine ⟨i,g,List.mem_filter.mpr ⟨mg,?_⟩,rfl⟩
      simp only [oddHot,heated,u,dg,Bool.and_true,Bool.true_and,bne_iff_ne]
      exact z
    have eq : nib 2 (val g) = nib 2 (tail g) := by
      rw [←t] at z
      unfold nib;unfold in12 stripe at z
      bv_decide
    have o : odd2 (tail g) := by unfold odd2;rw [←eq];exact dg
    have j : key (tail g) = K ∧ ∃ y ∈ F.filter oddHot, nib 2 (tail g) = nib 2 (val y) := by
      by_cases tt : quiet g.1 <;> simp only [tail,tt,if_true,if_false,Bool.false_eq_true] at q o ⊢
      · exact b q o
      exact a tt o
    rw [e,eq]
    exact j
  have nq : ¬quiet g.1 ∧ ¬quiet g.2 := by simpa [incoming,nv] using u
  have c : charged g := by simp [charged,nv,u]
  have base (f : key g.1 = K ∨ key g.2 = K) : odd2 (portK K g) = false := by
    apply zero
    apply List.mem_append_left
    apply List.mem_map_of_mem
    exact List.mem_filter.mpr ⟨mg,by simpa [readsK,c] using f⟩
  have l : odd2 g.1 = false := by
    cases y : odd2 g.1
    · rfl
    have e := (a nq.1 y).1
    have r := base (.inl e)
    simp [portK,e,y] at r
  have r : odd2 g.2 = false := by
    cases y : odd2 g.2
    · rfl
    have e := (b nq.2 y).1
    have j : key g.1 ≠ K := by
      intro i
      apply nv
      rw [keyZero,val,keyAdd,i,e,BitVec.xor_self]
      rfl
    have r := base (.inr e)
    simp [portK,j,y] at r
  simp [val,odd2Xor,l,r] at dg

theorem oddChar : Character odd2 := by
  refine ⟨odd2Xor,?_⟩
  intro x h
  unfold odd2 TwoGap.Shear.parity nib
  unfold in12 stripe at h
  bv_decide

theorem chiOddChar {t : Nat} (m : t ∈ axes 1) :
    Character (fun x => chi t x ^^ odd2 x) := by
  refine ⟨?_,?_⟩
  · intro x y
    rw [chiXor,odd2Xor]
    bv_decide
  intro x h
  simp [(chiCharacter m).support x h,oddChar.support x h]
end MC.Cut.Strip.Fold.Triad.Exterior
