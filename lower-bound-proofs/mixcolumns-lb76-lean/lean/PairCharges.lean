import FullBudget
import SmallSlots
namespace MC.Lift
open MC.Short MC.Sharing MC.Innovations MC.Reverse
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Sharing.pairs
set_option maxHeartbeats 5000000
set_option maxRecDepth 7000
noncomputable section
open Classical

def good (t : Bool) (S : Word) (x : Mask) := x ∈ pairs (core t) ∨ x ∈ S
def ink (t : Bool) (x : Mask) :=
  if x ∈ pairs (core t) then lab t x else (Mark.unary t x).headD 0
def delta (t : Bool) (x y : Mask) := ink t x ^^^ ink t y ^^^ ink t (x ^^^ y)
def singles (t : Bool) (x : Mask) :=
  (Mark.unary t x).tail.map fun z => (Mark.unary t x).headD 0 ^^^ z
def doubles (t : Bool) : Word → Word
  | [] => []
  | x::xs => xs.map (delta t x) ++ doubles t xs
def fund (t : Bool) (S : Word) := S.flatMap (singles t) ++ doubles t S
variable {t : Bool} {S : Word} {x y z : Mask}

theorem fundLen (t : Bool) (S : Word) :
    (fund t S).length ≤ (Mark.limit t - 1)*S.length + Mark.amount S.length := by
  induction S with
  | nil => simp [fund,doubles,Mark.amount]
  | cons x S ih =>
    have h : (singles t x).length ≤ Mark.limit t - 1 := by
      rw [singles,List.length_map,List.length_tail]
      exact Nat.sub_le_sub_right (Mark.cap t x) _
    simp only [fund,List.length_append,List.flatMap_cons,doubles,List.length_map,List.length_cons,
      Nat.mul_succ,Mark.amount] at ih ⊢
    omega

theorem singleStep (a : x ∈ pairs (core t)) (b : y ∈ pairs (core t))
    (g : good t S (x ^^^ y)) : delta t x y ∈ sums (fund t S) := by
  rw [delta,ink,if_pos a,ink,if_pos b,ink]
  split
  · rename_i i
    rw [pair_law a b i rfl,BitVec.xor_self]
    exact zero _
  · rename_i i
    rcases firstDiff (Mark.locate t a b) with u|u
    · rw [u];exact zero _
    exact memberSum (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨_,g.resolve_left i,u⟩)))

theorem doubleStep (a : x ∈ S) (b : y ∈ S) :
    delta t x y ∈ doubles t S ∨ delta t x y = 0 := by
  induction S with
  | nil => contradiction
  | cons u S ih =>
    rw [doubles,List.mem_append]
    rcases List.mem_cons.mp a with rfl|p <;> rcases List.mem_cons.mp b with rfl|q
    · right
      rw [delta,BitVec.xor_self,BitVec.xor_self,BitVec.zero_xor]
      change ink t 0 = 0
      rw [ink,if_pos (Mark.pairZero t).1]
      exact (Mark.pairZero t).2
    · exact .inl (.inl (List.mem_map.mpr ⟨y,q,rfl⟩))
    · have e : delta t y x = delta t x y := by
        unfold delta;rw [BitVec.xor_comm y x,BitVec.xor_comm (ink t y)]
      exact .inl (.inl (List.mem_map.mpr ⟨x,p,e⟩))
    exact (ih p q).imp Or.inr id

theorem twoStep (t : Bool) (a : x ∈ S) (b : y ∈ S) : delta t x y ∈ sums (fund t S) := by
  rcases doubleStep (t:=t) a b with u|u
  · exact memberSum (List.mem_append.mpr (.inr u))
  rw [u];exact zero _

theorem evenLaw (a : good t S x) (b : good t S y) (c : good t S z)
    (eq : x ^^^ y = z) : ink t x ^^^ ink t y ^^^ ink t z ∈ sums (fund t S) := by
  have l : x ^^^ z = y := by bv_decide
  have r : y ^^^ z = x := by bv_decide
  have left : delta t x z = ink t x ^^^ ink t y ^^^ ink t z := by rw [delta,l];ac_rfl
  have right : delta t y z = ink t x ^^^ ink t y ^^^ ink t z := by rw [delta,r];ac_rfl
  have same : delta t x y = ink t x ^^^ ink t y ^^^ ink t z := by rw [delta,eq]
  rcases a with a|a <;> rcases b with b|b
  · rw [← same];exact singleStep a b (eq.symm ▸ c)
  · rcases c with c|c
    · rw [← left];exact singleStep a c (l.symm ▸ Or.inr b)
    rw [← right];exact twoStep _ b c
  · rcases c with c|c
    · rw [← right];exact singleStep b c (r.symm ▸ Or.inr a)
    rw [← left];exact twoStep _ a c
  rw [← same];exact twoStep _ a b

/-- Fix one decomposition for an odd wire whenever it has a boundary contact. -/
def readable (t : Bool) (S : Word) (x : Mask) :=
  ∃ b ∈ core t, good t S (x ^^^ b)
def tone (t : Bool) (S : Word) (x : Mask) :=
  if x ∈ core t then lab t x else
    if p : readable t S x then
      let b := Classical.choose p
      lab t b ^^^ ink t (x ^^^ b)
    else 0

theorem oddLaw (a : y ∈ core t) (b : good t S z) (eq : x ^^^ y = z) :
    tone t S x ^^^ lab t y ^^^ ink t z ∈ sums (fund t S) := by
  by_cases c : x ∈ core t
  · rw [tone,if_pos c,← eq,ink,if_pos (in_pairs c a),((facts t).2.2.2.2 x c).1 y a,BitVec.xor_self]
    exact zero _
  have p : readable t S x := ⟨y,a,eq.symm ▸ b⟩
  let w := Classical.choose p
  obtain ⟨mw,m⟩ := Classical.choose_spec p
  have u := evenLaw (x:=x ^^^ w) (y:=z) (z:=w ^^^ y) m b (.inl (in_pairs mw a)) (by bv_decide)
  have k : ink t (w ^^^ y) = lab t w ^^^ lab t y := by
    rw [ink,if_pos (in_pairs mw a),((facts t).2.2.2.2 _ mw).1 _ a]
  rw [k] at u
  rw [tone,if_neg c,dif_pos p]
  change lab t w ^^^ ink t (x ^^^ w) ^^^ lab t y ^^^ ink t z ∈ _
  rwa [show lab t w ^^^ ink t (x ^^^ w) ^^^ lab t y ^^^ ink t z =
    ink t (x ^^^ w) ^^^ ink t z ^^^ (lab t w ^^^ lab t y) by ac_rfl]

end
end MC.Lift
