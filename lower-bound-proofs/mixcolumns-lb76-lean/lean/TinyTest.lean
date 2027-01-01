import Greedy
namespace MC.Distance
open MC.Short MC.Sharing MC.Slots
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def options := [0,1,2,4,8,16]
def allowance (w : Nat) := if w = 0 then 2 else 0
def Rep (S : Word) (v z : Mask) :=
  ∃ w ∈ options, ∃ x y, mix x ^^^ y = eval S w ^^^ v ∧ wt x + wt y ≤ allowance w ∧
    z = BitVec.ofNat 32 w ^^^ stamp x

def Good (S : Word) (f : Test) := ∀ i ∈ pool, ∀ z, valid S (i,z) → f z = false

theorem budgets :
    ∀ i ∈ options, ∀ j ∈ options, ∀ k ∈ options,
      ((i ^^^ j ^^^ k) = 0 ∨ (i ^^^ j ^^^ k) ∈ pool) ∧
      allowance i + allowance j + allowance k ≤ cost (i ^^^ j ^^^ k) := by decide +kernel

theorem triple {S : Word} {f : Test} (ad : Additive f) (ok : Good S f)
    {a b c u v w : Mask} (ha : Rep S a u) (hb : Rep S b v) (hc : Rep S c w)
    (e : a ^^^ b = c) : (f u ^^ f v) = f w := by
  obtain ⟨i,mi,x,y,ea,da,rfl⟩ := ha
  obtain ⟨j,mj,r,s,eb,db,rfl⟩ := hb
  obtain ⟨k,mk,t,z,ec,dc,rfl⟩ := hc
  obtain ⟨m,d⟩ := budgets i mi j mj k mk
  let total := (BitVec.ofNat 32 i ^^^ stamp x) ^^^ (BitVec.ofNat 32 j ^^^ stamp r) ^^^
    (BitVec.ofNat 32 k ^^^ stamp t)
  have rel : valid S (i ^^^ j ^^^ k,total) := by
    refine ⟨x ^^^ r ^^^ t,y ^^^ s ^^^ z,?_,?_,?_⟩
    · change mix _ ^^^ _ = eval S (i ^^^ j ^^^ k)
      rw [mixAdd,mixAdd,evalAdd,evalAdd]
      have p : mix x ^^^ mix r ^^^ mix t ^^^ (y ^^^ s ^^^ z) =
          (mix x ^^^ y) ^^^ (mix r ^^^ s) ^^^ (mix t ^^^ z) := by ac_rfl
      rw [p,ea,eb,ec,← e]
      generalize eval S i = A;generalize eval S j = B;generalize eval S k = C
      bv_decide
    · have := sub x r;have := sub y s;have := sub (x ^^^ r) t;have := sub (y ^^^ s) z
      change _ ≤ cost (i ^^^ j ^^^ k)
      omega
    · simp only [total,BitVec.ofNat_xor,stampAdd];ac_rfl
  have h : f total = false := by
    rcases m with m|m
    · have p : total = 0 := small rel m (by change cost (i ^^^ j ^^^ k) < 12;rw [m];decide)
      rw [p,Mark.addZero ad]
    exact ok _ m _ rel
  unfold total at h
  rw [ad,ad] at h
  exact (Bool.xor_left_inj.mp (h.trans (Bool.xor_self _).symm))

theorem neutral (S : Word) : Rep S 0 0 := by
  refine ⟨0,by decide,0,0,?_,by decide,rfl⟩
  rw [show eval S 0 = 0 by simp [eval,atBit]];rfl

theorem slotRep (S : Word) (i : Nat) (h : i < 5) :
    Rep S (entry S i) (unit i) := by
  have m : ∀ j ∈ List.range 5, (1 <<< j : Nat) ∈ options := by decide +kernel
  refine ⟨1 <<< i,m _ (List.mem_range.mpr h),0,0,?_,?_,?_⟩
  · have p : eval S (1 <<< i) = entry S i := by
      have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases d with rfl|rfl|rfl|rfl|rfl <;> simp (config := { decide := true }) [eval,atBit]
    rw [p];simp; rfl
  · exact Nat.zero_le _
  · have d : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases d with rfl|rfl|rfl|rfl|rfl <;> decide

theorem hasSlot {S : Word} (len : S.length ≤ 5) {x : Mask} (m : x ∈ S) :
    ∃ z, Rep S x z := by
  obtain ⟨i,u⟩ := List.mem_iff_getElem?.mp m
  obtain ⟨l,_⟩ := List.getElem?_eq_some_iff.mp u
  have p := slotRep S i (by omega)
  rw [entry,u] at p
  exact ⟨_,p⟩

noncomputable def choose (S : Word) (f : Test) (x : Mask) : Bool := by
  classical
  exact if h : ∃ z, Rep S x z then f (Classical.choose h) else false

theorem chosen {S : Word} {f : Test} (ad : Additive f) (ok : Good S f)
    {x z : Mask} (h : Rep S x z) : choose S f x = f z := by
  have m : ∃ z, Rep S x z := ⟨z,h⟩
  unfold choose
  rw [dif_pos m]
  simpa only [Mark.addZero ad,Bool.xor_false] using
    triple ad ok (Classical.choose_spec m) (neutral S) h (by simp)
end MC.Distance
