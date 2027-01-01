import Owner
import Accounts
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def sites (t : Bool) := if t then [6,5,4,3,2,1,0] else [5,6,7,0,2]
def nextSite (t : Bool) (j : Nat) := (j + (if t then 7 else 1)) % 8
def prevSite (t : Bool) (j : Nat) := (j + (if t then 1 else 7)) % 8
def marker (t : Bool) (j : Nat) :=
  reduceWord ((List.range 4).flatMap fun i => [unit (8*i+j),(rows t)[8*i+j]!])

def place (t : Bool) (L : Bundle) : Nat :=
  (rows t).findIdx (fun y => L.any (·.contains y)) % 8

def bucket (t : Bool) (h : Mask) := ((table (core t))[h]?).getD []
def site (t : Bool) (h : Mask) := place t (bucket t h)

def differences (L : Bundle) : Bundle :=
  L.flatMap fun a => L.map fun b => reduceWord (a ++ b)

def sums (S T : Bundle) :=
  S.flatMap fun a => T.map fun b => reduceWord (a ++ b)

def covers (S T : Bundle) := T.all fun w => S.contains w
def spanCheck (t : Bool) :=
  let F := fullRows (core t)
  let C := (candidates t).map fun r => (place t r.2, differences r.2)
  let B := pairs (core t)
  F.all fun p =>
    let j := place t p.2
    (sites t).contains j &&
    F.all fun q => p.1 == q.1 || place t q.2 != j || B.contains (p.1 ^^^ q.1) ||
      let S := sums (differences p.2) (differences q.2)
      S.contains (marker t j) &&
      C.all fun r => r.1 != j || covers S r.2

theorem spanOK (t : Bool) : spanCheck t = true := by cases t <;> native_decide

def Quiet (f : Mask → Bool) (S : Bundle) := ∀ w ∈ S, parity f w = false

theorem quietDiff {f : Mask → Bool} {L : Bundle} {b : Bool}
    (p : ∀ w ∈ L, parity f w = b) : Quiet f (differences L) := by
  intro w m
  obtain ⟨x,i,u⟩ := List.mem_flatMap.mp m
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp u
  rw [reduceEval,parity_append,p _ i,p _ j,Bool.xor_self]

theorem quietSum {f : Mask → Bool} {S T : Bundle} (a : Quiet f S) (b : Quiet f T) :
    Quiet f (sums S T) := by
  intro w m
  obtain ⟨x,i,u⟩ := List.mem_flatMap.mp m
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp u
  rw [reduceEval,parity_append,a _ i,b _ j];rfl

theorem Quiet.sub {f : Mask → Bool} {S T : Bundle} (a : Quiet f S)
    (b : covers S T = true) : Quiet f T :=
  fun w i => a w (List.contains_iff_mem.mp (List.all_eq_true.mp b w i))

theorem fullSpec {t : Bool} {gs : List Gate} {h : Mask} (m : Full gs (core t) h) :
    (h,bucket t h) ∈ fullRows (core t) ∧
    ∀ w ∈ bucket t h, ∃ e ∈ listed t gs, Witness3 t gs h e w := by
  obtain ⟨L,i,s⟩ := m
  have g := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_filter.mp i).1
  have y : bucket t h = L := by simp [bucket,g]
  rw [y]
  refine ⟨i,?_⟩
  intro w mw
  obtain ⟨a,ma,b,mb,c,mc,r,p,mp,q,mq,hp,hq⟩ := s _ mw
  exact ⟨b ^^^ c, repListed ⟨b,mb,c,mc,rfl,q,mq,hq⟩,a,ma,b,mb,c,mc,r,rfl,p,mp,q,mq,hp,hq⟩
end MC.Lane
