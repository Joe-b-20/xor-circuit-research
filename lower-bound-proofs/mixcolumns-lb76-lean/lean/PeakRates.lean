import PeakCut
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten
set_option maxHeartbeats 5600000
set_option maxRecDepth 6000

def thin (r u : Nat) : Int := if r = 0 then ((2-u : Nat) : Int) else 0

structure Row where
  n : Int
  h : Int
  f : Int
  z : Int
  o : Int
  v : Int
  p : Int
  j : Int
  k : Int
  t : Int

def test (q l : Nat) (a : Row) := decide (
    6*a.n+6*a.j+6*a.t+2*a.o ≤ 18*a.h+3*a.z+a.p ∧
    4*a.n+4*a.j+2*a.t ≤ 10*a.h+2*a.f+2*a.z+a.p ∧
    6*a.n+6*a.j+6*a.t+2*a.o ≤ 18*a.h+3*a.z+a.v ∧
    20*a.n+20*a.j+22*a.t+6*a.o ≤ 64*a.h+8*a.z+3*a.p ∧
    (q ≤ l+1 ∨ q ≤ 2 → 4*a.n+5*a.t ≤ 10*a.h+2*a.f+2*a.z+a.k) ∧
    (q ≠ 5 → 20*a.n+20*a.j+22*a.t+6*a.o ≤ 64*a.h+8*a.z+3*a.v) ∧
    (l = 0 ∧ q ≤ 2 → a.n+a.t ≤ 2*a.h+a.f) ∧
    (q ≤ l+1 ∨ q ≤ 4 ∨ (7 ≤ q ∧ q ≤ l+3) →
       18*a.n+6*a.j+24*a.t+6*a.o ≤ 54*a.h+9*a.z+2*a.v+a.k))

def unit (q r u k : Nat) : Row :=
  ⟨r+u,1,isFull r u,weightedU r u,PrivateHelper.eligible r u,Five.price q u,pairCost u,
    emptyRow r u,pairCost k,thin r u⟩

theorem check : ∀ q ∈ List.range 10, ∀ l ∈ List.range (q+1), ∀ r ∈ List.range 4,
    ∀ u ∈ List.range (q+1), ∀ k ∈ List.range (l+1), u+l ≤ k+q → (0 < r → u ≤ k) →
      test q l (unit q r u k) = true := by native_decide

def plus (a b : Row) : Row :=
  ⟨a.n+b.n,a.h+b.h,a.f+b.f,a.z+b.z,a.o+b.o,a.v+b.v,a.p+b.p,a.j+b.j,a.k+b.k,a.t+b.t⟩

theorem sum {q l : Nat} {a b : Row} (p : test q l a) (s : test q l b) :
    test q l (plus a b) := by
  simp only [test,decide_eq_true_eq,plus] at *
  repeat' apply And.intro
  all_goals omega

theorem relax {q l : Nat} (a b : Row) (s : test q l a)
    (n : b.n ≤ a.n) (h : a.h ≤ b.h) (f : a.f ≤ b.f) (z : a.z ≤ b.z)
    (o : b.o ≤ a.o) (v : a.v ≤ b.v) (p : a.p ≤ b.p) (j : b.j ≤ a.j)
    (k : a.k ≤ b.k) (t : b.t ≤ a.t) : test q l b := by
  simp only [test,decide_eq_true_eq] at *
  repeat' apply And.intro
  all_goals omega

noncomputable section
open Classical
variable {gs : List Gate} {H : Word}

def account (gs : List Gate) (H : Word) : Row :=
  ⟨(allContacts true gs H).length,H.length,total true gs H isFull,total true gs H weightedU,
    total true gs H PrivateHelper.eligible,Five.bill true gs H,(usedPairs true gs H).length,
    total true gs H emptyRow,(packOn true gs H (close gs)).length,total true gs H thin⟩

theorem relation (h : Mask) :
    let u := uCount true gs h
    let k := (links true gs h (close gs)).length
    u+(close gs).length ≤ k+(absent true gs).length ∧
      (0 < rCount true gs h → u ≤ k) := by
  let f := fun e => decide (Near e 4)
  have eq : links true gs h (close gs) = (missLinks true gs h).filter f := by
    simp only [close,missLinks,links,f,List.filter_filter]
    congr 1
    funext x; exact Bool.and_comm _ _
  dsimp only
  rw [eq]
  have v := Five.splitLength (missLinks true gs h) f
  have l : ((missLinks true gs h).filter fun x => !f x).length ≤ (far gs).length := by
    unfold missLinks links far
    exact ((List.filter_sublist (l:=absent true gs) (p:=fun e => decide (Touch gs (core true) h e))).filter (fun x => !f x)).length_le
  have p := partition gs
  unfold uCount
  refine ⟨by omega,?_⟩
  intro a
  have z : (missLinks true gs h).filter f = missLinks true gs h := by
    apply List.filter_eq_self.mpr
    intro e m
    obtain ⟨_,b,mb,_,_,r⟩ := linkMem.mp m
    have y := eqn_xor r
    have s : Near e 4 := (show e = b ^^^ h by bv_decide).symm ▸ (atom mb).add (oddThree a)
    exact decide_eq_true s
  rw [z]; exact Nat.le_refl _

theorem summed (wf : wellFormed gs) (fr : Fresh gs) (low : (absent true gs).length ≤ 9)
    (sub : H ⊆ helpers true gs) :
    test (absent true gs).length (close gs).length (account gs H) := by
  induction H with
  | nil =>
    simp only [account,Five.bill,total,allContacts,usedPairs,packOn,List.flatMap_nil,
      List.length_nil,List.map_nil,List.sum_nil,test,decide_eq_true_eq]
    omega
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have l : uCount true gs h ≤ (absent true gs).length := List.length_filter_le _ _
    have r : rCount true gs h ≤ 3 := (repLimit wf fr m).1
    have k : (links true gs h (close gs)).length ≤ (close gs).length := List.length_filter_le _ _
    have ll := partition gs
    have a := check (absent true gs).length (List.mem_range.mpr (by omega))
      (close gs).length (List.mem_range.mpr (by omega))
      (rCount true gs h) (List.mem_range.mpr (by omega)) (uCount true gs h) (List.mem_range.mpr (by omega))
      (links true gs h (close gs)).length (List.mem_range.mpr (by omega))
      (relation (gs:=gs) h).1 (relation h).2
    have e : account gs (h::H) =
        plus (unit (absent true gs).length (rCount true gs h) (uCount true gs h)
          (links true gs h (close gs)).length) (account gs H) := by
      simp only [account,Five.bill,unit,plus,total_cons,allContacts,usedPairs,packOn,List.flatMap_cons,
        List.length_append,List.length_map,orderSize,List.length_cons,Int.natCast_add,
        Int.natCast_one,pairCost,rCount,uCount]
      congr 1 <;> omega
    rw [e];exact sum a (ih s)
end
#print axioms MC.Peak.summed
end MC.Peak
