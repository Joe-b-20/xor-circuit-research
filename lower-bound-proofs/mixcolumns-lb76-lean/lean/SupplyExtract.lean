import SupplyFour
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
variable {G : List Gate} {I J : Word} {B : Board} {x y z : Mask} {r : Dict}
abbrev Terms := List (Nib × Mask)
def terms (B : Board) : Terms :=
  (B.filter (fun p => nib 4 p.1 == 0)).map (fun p => (nib 4 p.2,p.1))
def read (A : Terms) (i : Nat) :=
  A.foldr (fun p s => (if p.1.getLsbD i then p.2 else 0) ^^^ s) (0:Mask)
def imageMask : Mask := 0x8c8c8c8c
def hit (A : Terms) := ∀ i ∈ List.range 4,
  read A i &&& imageMask = rowAt (col 4) (4+8*i) &&& imageMask
theorem rows4 (i : Nat) (v : i ∈ List.range 4)
    (p : ∀ x ∈ primary B, nib 4 x ≠ 0 → localTo 4 x) :
    read (terms B) i &&& imageMask = rowAt B (4+8*i) &&& imageMask := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have t := ih (fun _ h => p _ (List.mem_cons_of_mem _ h))
    change _ = ((if b.2.getLsbD (4+8*i) then b.1 else 0) ^^^ rowAt B _) &&& _
    rw [terms,List.filter_cons]
    split
    · rw [List.map_cons]
      change ((if (nib 4 b.2).getLsbD i then b.1 else 0) ^^^ read (terms B) i) &&& _ = _
      rw [Right.toBit b.2 v];bv_decide
    next a =>
      have e := p _ List.mem_cons_self (fun s => a (beq_iff_eq.mpr s))
      change read (terms B) i &&& _ = _
      unfold localTo stripe at e
      unfold imageMask at *
      bv_decide

theorem padded (A : Terms) (h : hit A) (n : A.length ≤ 4) :
    ∃ a b c d u v w z, lines a b c d u v w z ∧
      [(a,u),(b,v),(c,w),(d,z)] ⊆ (0,0)::A ∧ (A.length < 4 → d = 0) := by
  have t (a b c d : Nib) (u v w z : Mask) (s : hit [(a,u),(b,v),(c,w),(d,z)]) :
      lines a b c d u v w z := by
    have e : ∀ i ∈ List.range 4, ∀ B : Terms, read B i &&& imageMask =
        rowAt (col 4) (4+8*i) &&& imageMask → read B i &&& imageMask =
        (([0x8888,0x888800,0x88880000,0x88000088] : Word)[i]?.getD 0) := by
      have k : ∀ i ∈ List.range 4, rowAt (col 4) (4+8*i) &&& imageMask =
           (([0x8888,0x888800,0x88880000,0x88000088] : Word)[i]?.getD 0) := by native_decide
      exact fun i m B b => b.trans (k i m)
    have p := fun i m => e i m _ (s i m)
    have q (i) : read [(a,u),(b,v),(c,w),(d,z)] i = xor4 a b c d u v w z i := by
      simp only [read,List.foldr_cons,List.foldr_nil,xor4];bv_decide
    rw [lines,←q,←q,←q,←q]
    exact ⟨p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)⟩
  have l : hit (A ++ List.replicate (4-A.length) (0,0)) := by
    intro i m
    have zero (n : Nat) : read (List.replicate n (0,0)) i = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change ((if (0:Nib).getLsbD i then (0:Mask) else 0) ^^^ read _ i) = _
        rw [ih];simp
    unfold read
    rw [List.foldr_append]
    unfold read at zero
    rw [zero]
    exact h _ m
  match A with
  | [] => exact ⟨0,0,0,0,0,0,0,0,t _ _ _ _ _ _ _ _ l,by simp⟩
  | [(a,u)] => exact ⟨a,0,0,0,u,0,0,0,t _ _ _ _ _ _ _ _ l,by simp⟩
  | [(a,u),(b,v)] => exact ⟨a,b,0,0,u,v,0,0,t _ _ _ _ _ _ _ _ l,by simp⟩
  | [(a,u),(b,v),(c,w)] => exact ⟨a,b,c,0,u,v,w,0,t _ _ _ _ _ _ _ _ l,by simp⟩
  | [(a,u),(b,v),(c,w),(d,z)] => exact ⟨a,b,c,d,u,v,w,z,t _ _ _ _ _ _ _ _ h,by simp⟩
  | _::_::_::_::_::_ => simp at n

def admits (S : Word) := ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, basis x y z
def canPay (S : Word) (d : Nat) := admits S ∨
    (0 < d ∧ ∃ x ∈ S, ∃ y ∈ S, admits ((x ^^^ y)::S))
def simple (x : Mask) := valid x ∧ (Twelve.diag (point x) ∨ point x = 0)

theorem enough {A : Terms} {S : Word} {d : Nat} (h : hit A) (n : A.length ≤ 4)
    (k : ∀ t ∈ (0,0)::A, t.2 ∈ S ∧ inside t.1 r)
    (b : d = 0 → ∀ t ∈ (0,0)::A, simple t.2) (g : d ≠ 0 → A.length = 4 → narrow r) :
    canPay S d := by
  obtain ⟨a,b',c,e,u,v,w,z,p,q,i⟩ := padded A h n
  have k1 := k _ (q List.mem_cons_self)
  have k2 := k _ (q (List.mem_cons_of_mem _ List.mem_cons_self))
  have k3 := k _ (q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have k4 := k _ (q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have direct1 (f : direct u v w z) : canPay S d := by
    left
    rcases f with f|f|f|f
    · exact ⟨_,k1.1,_,k2.1,_,k3.1,f⟩
    · exact ⟨_,k1.1,_,k2.1,_,k4.1,f⟩
    · exact ⟨_,k1.1,_,k3.1,_,k4.1,f⟩
    exact ⟨_,k2.1,_,k3.1,_,k4.1,f⟩
  by_cases j : d = 0
  · have s := fun t m => b j t (q m)
    simp only [List.forall_mem_cons] at s
    obtain ⟨l,m,t,y,_⟩ := s
    exact direct1 (lift3 _ _ _ _ _ _ _ _ p (.inr ⟨l.1,m.1,t.1,y.1,l.2,m.2,t.2,y.2⟩))
  by_cases y : A.length < 4
  · exact direct1 (lift3 _ _ _ _ _ _ _ _ p (.inl (i y)))
  have v1 := notRich (g j (by omega)) k1.2 k2.2 k3.2 k4.2
  rcases lift4 _ _ _ _ _ _ _ _ p v1 with s|s
  · exact direct1 s
  right
  have use {a b c e} (i : a ∈ S) (j : b ∈ S) (k : c ∈ S) (l : e ∈ S)
      (m : basis (a ^^^ b) c e) : ∃ x ∈ S, ∃ y ∈ S, admits ((x ^^^ y)::S) :=
    ⟨_,i,_,j,_,List.mem_cons_self,_,List.mem_cons_of_mem _ k,_,List.mem_cons_of_mem _ l,m⟩
  refine ⟨by omega,?_⟩
  rcases s with s|s|s|s|s|s
  · exact use k1.1 k2.1 k3.1 k4.1 s
  · exact use k1.1 k3.1 k2.1 k4.1 s
  · exact use k1.1 k4.1 k2.1 k3.1 s
  · exact use k2.1 k3.1 k1.1 k4.1 s
  · exact use k2.1 k4.1 k1.1 k3.1 s
  exact use k3.1 k4.1 k1.1 k2.1 s
end MC.Cut.Strip.Supply
