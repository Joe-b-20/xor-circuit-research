import CountingBits
import Innovations
namespace MC.Mark
open MC.Short MC.Sharing MC.Innovations
open MC.FourTerm (packBits packSize packInj)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

def dot (i : Nat) (x : Mask) := oddMask (x &&& BitVec.ofNat 32 i)

theorem dotAdd (i : Nat) : Additive (dot i) := by
  intro x y
  unfold dot
  rw [show (x ^^^ y) &&& BitVec.ofNat 32 i =
    (x &&& BitVec.ofNat 32 i) ^^^ (y &&& BitVec.ofNat 32 i) by
      generalize BitVec.ofNat 32 i = z;bv_decide]
  exact odd_additive _ _

theorem targetCode (t : Bool) :
    let L := (special t).map (lab t)
    (List.range (2^width t)).all (fun i => packBits (L.map (dot i)) == i) = true := by
  have m : (special t).map (lab t) = (List.range (width t)).map unit := by
    have e : (let M := Innovations.table t
              (special t).map (fun x => M[x]?.getD 0)) = (List.range (width t)).map unit := by
      cases t <;> native_decide
    exact e
  dsimp only
  rw [m]
  cases t <;> native_decide

attribute [local irreducible] dot MC.Innovations.lab MC.Short.oddMask
theorem dotRank (t : Bool) (U : Word) (property :
    ∀ f : Test, Additive f → Zero f U → ∀ v ∈ special t, f (lab t v) = false) :
    width t ≤ U.length := by
  let code := fun i => packBits (U.map (dot i))
  have fit : ∀ i ∈ List.range (2^width t), code i ∈ List.range (2^U.length) := by
    intro i _
    apply List.mem_range.mpr
    simpa only [List.length_map] using packSize (U.map (dot i))
  have sep : ∀ i ∈ List.range (2^width t), ∀ j ∈ List.range (2^width t),
      code i = code j → i = j := by
    intro i hi j hj e
    have p : U.map (dot i) = U.map (dot j) := packInj (by simp) e
    let f := fun x => dot i x ^^ dot j x
    have ad : Additive f := by
      intro a b
      unfold f
      rw [dotAdd i a b,dotAdd j a b]
      simp only [Bool.xor_assoc];rw [Bool.xor_left_comm (dot i b)]
    have z : Zero f U := fun x h => by
      unfold f;rw [List.map_inj_left.mp p _ h,Bool.xor_self]
    have same : ((special t).map (lab t)).map (dot i) = ((special t).map (lab t)).map (dot j) := by
      apply List.map_congr_left
      intro v m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      have d := property f ad z x h
      unfold f at d
      exact Bool.xor_right_inj.mp (d.trans (Bool.xor_self _).symm) |>.symm
    have h := List.all_eq_true.mp (targetCode t)
    exact (beq_iff_eq.mp (h i hi)).symm.trans ((congrArg packBits same).trans (beq_iff_eq.mp (h j hj)))
  have b := RankLoss.fit code List.nodup_range fit sep
  rw [List.length_range,List.length_range] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b

def read (t : Bool) (f : Test) (x : Mask) := if oddMask x then f (lab t x) else false

theorem addZero {f : Test} (a : Additive f) : f 0 = false := by
  have h := a 0 0
  simpa using h

theorem pairZero (t : Bool) : 0 ∈ pairs (core t) ∧ lab t 0 = 0 := by
  have m : unit 0 ∈ core t := List.mem_append.mpr (.inl (by change unit 0 ∈ inputs;decide +kernel))
  have p := in_pairs m m
  have q := ((facts t).2.2.2.2 _ m).1 _ m
  simp at p q
  exact ⟨p,q⟩

def Scalar (t : Bool) (f : Test) (S : Word) (x : Mask) (i : Bool) :=
  (x ∈ pairs (core t) ∧ i = f (lab t x)) ∨ (x ∈ S ∧ i = false)

theorem scalar {t : Bool} {S : Word} {x : Mask} {i : Bool} {f : Test}
    (even : ∀ v ∈ S, oddMask v = false) (ad : Additive f)
    (b : Block (core t) S (read t f) x i) : Scalar t f S x i := by
  cases b with
  | empty => exact .inl ⟨(pairZero t).1,by rw [(pairZero t).2,addZero ad]⟩
  | slot m => exact .inr ⟨m,by rw [read,if_neg (by simp [even _ m])]⟩
  | pair a b =>
    exact .inl ⟨in_pairs a b,by
      rw [read,read,if_pos (boundary_odd t _ a),if_pos (boundary_odd t _ b),
        ((facts t).2.2.2.2 _ a).1 _ b,ad _ _]⟩

end MC.Mark
