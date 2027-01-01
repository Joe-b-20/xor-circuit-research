import RightPrice
import TwelveResult
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
variable {L : List V} {u v w z : V}

def got (L : List V) := ∀ x ∈ Twelve.fixed, Known L x

theorem coverage : ∀ a b c : V, base3 a b c →
    (List.range 4).any fun i => reps.any fun D =>
      (D ++ Twelve.fixed).all fun y => ([a,b,c] ++ Twelve.fixed).any fun x => roll i x == y := by
  native_decide

theorem directCount (m : Ordered L) (h : got L) (a : Known L u) (b : Known L v) (c : Known L w)
    (d : base3 u v w) : 12 ≤ L.length := by
  obtain ⟨i,r,s⟩ := List.any_eq_true.mp (coverage _ _ _ d)
  obtain ⟨D,e,p⟩ := List.any_eq_true.mp s
  have l : D ++ Twelve.fixed ⊆ L.map (roll i) := by
    intro y q
    obtain ⟨x,t,cx⟩ := List.any_eq_true.mp (List.all_eq_true.mp p _ q)
    have n := List.all_eq_true.mp (notFree _ e).2.2 _ q
    rw [← beq_iff_eq.mp cx,(show ∀ i ∈ List.range 4, ∀ x, free (roll i x) = free x by
      native_decide) _ r] at n
    have o : Known L x := by
      simp only [List.cons_append,List.nil_append,List.mem_cons] at t
      rcases t with rfl|rfl|rfl|t
      · exact a
      · exact b
      · exact c
      exact h _ t
    exact List.mem_map.mpr ⟨x,o.resolve_left (by simpa using n),beq_iff_eq.mp cx⟩
  have y := minimum (rotateOrdered m i) e l
  rwa [List.length_map] at y

theorem plusOne (m : Ordered L) (h : got L) (a : Known L u) (b : Known L v)
    (c : Known L w) (d : Known L z) (p : base3 (u ^^^ v) w z) : 11 ≤ L.length := by
  by_cases k : Known L (u ^^^ v)
  · have y := directCount m h k c d p; omega
  have inc : ∀ x, Known L x → Known ((u ^^^ v)::L) x :=
    fun _ t => t.imp_right (fun u => List.mem_cons_of_mem _ u)
  have e := directCount (.cons m a b k) (fun x y => inc x (h _ y)) (.inr List.mem_cons_self)
    (inc _ c) (inc _ d) p
  rw [List.length_cons] at e;omega

def readBit (A : List (Nib × V)) (i : Nat) : V :=
  A.foldr (fun p s => (if p.1.getLsbD i then p.2 else 0) ^^^ s) 0
def serves (A : List (Nib × V)) := readBit A 0 = 51 ∧ readBit A 1 = 102 ∧
    readBit A 2 = 76 ∧ readBit A 3 = 25

theorem useFour (m : Ordered L) (h : got L) {r : Dict} {A : List (Nib × V)} (e : serves A)
    (k : ∀ p ∈ A, Known L p.2 ∧ inside p.1 r)
    (f : A.length ≤ 4) (s : A.length = 4 → narrow r) : 11 ≤ L.length := by
  obtain ⟨a,b,c,d,u,v,w,z,eq⟩ : ∃ a b c d u v w z,
      (A ++ List.replicate (4 - A.length) (0,0)) = [(a,u),(b,v),(c,w),(d,z)] := by
    have l : (A ++ List.replicate (4 - A.length) (0,0)).length = 4 := by
      rw [List.length_append,List.length_replicate];omega
    generalize A ++ _ = M at l ⊢
    match M with
    | [(a,u),(b,v),(c,w),(d,z)] => exact ⟨a,b,c,d,u,v,w,z,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  have all : ∀ p ∈ [(a,u),(b,v),(c,w),(d,z)], Known L p.2 ∧ inside p.1 r := by
    rw [← eq]
    intro p y
    rcases List.mem_append.mp y with t|t
    · exact k _ t
    have j := (List.mem_replicate.mp t).2
    subst p
    exact ⟨.inl (by decide),by change inside 0 r;rw [inside,show flag 0 = 0 by decide];simp⟩
  obtain ⟨x1,x2,x3,x4,_⟩ := (show _ from by
    simpa only [List.forall_mem_cons] using all :
    (Known L u ∧ inside a r) ∧ (Known L v ∧ inside b r) ∧
      (Known L w ∧ inside c r) ∧ (Known L z ∧ inside d r) ∧
      ∀ p ∈ ([] : List (Nib × V)), Known L p.2 ∧ inside p.1 r)
  have nr : ¬rich a b c d := by
    by_cases q : A.length = 4
    · exact notRich (s q) x1.2 x2.2 x3.2 x4.2
    have l : (0,0) ∈ [(a,u),(b,v),(c,w),(d,z)] := by
      rw [← eq];exact List.mem_append.mpr (.inr (List.mem_replicate.mpr ⟨by omega,rfl⟩))
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at l
    rcases l with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> simp only [rich,show evenLabel 0 = false by decide,Bool.and_false,Bool.false_and,Bool.false_eq_true,not_false_eq_true]
  have extra (n : Nat) (i : Nat) : readBit (List.replicate n (0,0)) i = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ]
      change (if (0 : Nib).getLsbD i then 0 else 0) ^^^ readBit _ _ = _
      rw [ih];simp
  have rows (i : Nat) : dot a b c d u v w z i = readBit A i := by
    have y := congrArg (fun B => readBit B i) eq
    change readBit _ i = readBit _ i at y
    unfold readBit at y
    rw [List.foldr_append] at y
    unfold readBit at extra
    rw [extra] at y
    rw [readBit,y]
    simp only [List.foldr_cons,List.foldr_nil,dot];bv_decide
  have p := basis4 a b c d u v w z nr ((rows 0).trans e.1) ((rows 1).trans e.2.1)
    ((rows 2).trans e.2.2.1) ((rows 3).trans e.2.2.2)
  rcases p with p|p|p|p|p|p|p|p|p|p
  · exact Nat.le_trans (by decide) (directCount m h x1.1 x2.1 x3.1 p)
  · exact Nat.le_trans (by decide) (directCount m h x1.1 x2.1 x4.1 p)
  · exact Nat.le_trans (by decide) (directCount m h x1.1 x3.1 x4.1 p)
  · exact Nat.le_trans (by decide) (directCount m h x2.1 x3.1 x4.1 p)
  · exact plusOne m h x1.1 x2.1 x3.1 x4.1 p
  · exact plusOne m h x1.1 x3.1 x2.1 x4.1 p
  · exact plusOne m h x1.1 x4.1 x2.1 x3.1 p
  · exact plusOne m h x2.1 x3.1 x1.1 x4.1 p
  · exact plusOne m h x2.1 x4.1 x1.1 x3.1 p
  exact plusOne m h x3.1 x4.1 x1.1 x2.1 p
end MC.Cut.Strip.Right
