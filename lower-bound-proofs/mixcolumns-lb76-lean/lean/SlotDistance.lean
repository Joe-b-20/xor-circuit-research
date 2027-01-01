import Weights
import FiveSlots
import MarkRank
namespace MC.Distance
open MC.Short MC.Sharing MC.Slots
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def stamp (x : Mask) := tag x <<< 1
theorem stampAdd (x y : Mask) : stamp (x ^^^ y) = stamp x ^^^ stamp y := by
  unfold stamp;rw [tagAdd];generalize tag x = a;generalize tag y = b
  unfold Mask at *;bv_decide

def entry (S : Word) (i : Nat) := S[i]?.getD 0
def atBit (S : Word) (i w : Nat) := if w.testBit i then entry S i else 0
def eval (S : Word) (w : Nat) :=
  atBit S 0 w ^^^ atBit S 1 w ^^^ atBit S 2 w ^^^ atBit S 3 w ^^^ atBit S 4 w
theorem evalAdd (S : Word) (x y : Nat) : eval S (x ^^^ y) = eval S x ^^^ eval S y := by
  have a (i : Nat) : atBit S i (x ^^^ y) = atBit S i x ^^^ atBit S i y := by
    simp only [atBit,Nat.testBit_xor]
    cases x.testBit i <;> cases y.testBit i <;> simp
  simp only [eval,a]
  ac_rfl

abbrev Term := Nat × Mask
def rowOK (S : Word) (r : Term) (n : Nat) :=
  ∃ x y, mix x ^^^ y = eval S r.1 ∧ wt x + wt y ≤ n ∧
    r.2 = BitVec.ofNat 32 r.1 ^^^ stamp x
def valid (S : Word) (r : Term) := rowOK S r (cost r.1)
def combine (a b : Term) : Term := (a.1 ^^^ b.1, a.2 ^^^ b.2)

theorem plus {S : Word} {a b : Term} {n m : Nat}
    (h : rowOK S a n) (k : rowOK S b m) :
    rowOK S (combine a b) (n+m) := by
  obtain ⟨x,y,e,d,u⟩ := h
  obtain ⟨v,w,f,g,t⟩ := k
  refine ⟨x ^^^ v,y ^^^ w,?_,?_,?_⟩
  · simp only [combine,mixAdd,evalAdd,← e,← f];ac_rfl
  · have := sub x v;have := sub y w;omega
  · simp only [combine,u,t,BitVec.ofNat_xor,stampAdd];ac_rfl

theorem small {S : Word} {r : Term} {n : Nat} (a : rowOK S r n)
    (z : r.1 = 0) (l : n < 12) : r.2 = 0 := by
  obtain ⟨x,y,e,b,d⟩ := a
  rw [z,show eval S 0 = 0 by simp [eval,atBit]] at e
  rw [d,z,stamp,tiny e (by omega)];rfl

def pool := domain 1
theorem unique {S : Word} {w : Nat} {x y : Mask}
    (m : w ∈ pool) (a : valid S (w,x)) (b : valid S (w,y)) : x = y := by
  have c : ∀ i ∈ pool, cost i ≤ 4 := by decide +kernel
  have h := small (plus a b) (by simp [combine]) (by have := c _ m; exact (by change cost w + cost w < 12; omega))
  change x ^^^ y = 0 at h
  exact (BitVec.xor_right_inj x).mp (h.trans (show x ^^^ x = 0 by simp).symm) |>.symm

def fold (L : List Term) := L.foldr combine (0,0)
theorem summed {S : Word} {L : List Term} (p : ∀ r ∈ L, valid S r) :
    rowOK S (fold L) ((L.map Prod.fst).map cost).sum := by
  induction L with
  | nil => exact ⟨0,0,rfl,by decide,rfl⟩
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons]
    exact plus (p _ List.mem_cons_self) (ih (fun _ m => p _ (List.mem_cons_of_mem _ m)))

theorem fstFold (L : List Term) (x : Nat) :
    (L.map Prod.fst).foldl (· ^^^ ·) x = x ^^^ (fold L).1 := by
  induction L generalizing x with
  | nil => simp [fold]
  | cons a L ih =>
    rw [List.map_cons,List.foldl_cons,ih,Nat.xor_assoc];rfl

def Free (L : List Term) :=
  ∀ U : List Term, U.Sublist L → U ≠ [] → (fold U).2 ≠ 0

theorem distance {S : Word} {L : List Term} (p : ∀ r ∈ L, valid S r) (f : Free L)
    : Long (L.map Prod.fst) := by
    intro ys sy ne eq
    obtain ⟨U,u,rfl⟩ := List.sublist_map_iff.mp sy
    rw [fstFold,Nat.zero_xor] at eq
    exact Nat.le_of_not_lt fun a => f U u (by rintro rfl;exact ne rfl)
      (small (summed (fun _ m => p _ (u.subset m))) eq a)
end MC.Distance
