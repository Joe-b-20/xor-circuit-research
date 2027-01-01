import RightCount
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
open Joint
variable {B : Board} {I J : Word} {f : Mask → V} {L : List V}

def ext (j : Nat) (f : Mask → V) (B : Board) : List (Nib × V) :=
  (B.filter (fun p => nib j p.1 == 0)).map fun p => (nib j p.2,f p.1)

theorem splitSize (j : Nat) (f : Mask → V) (B : Board) :
    (tile j j B).length + (ext j f B).length = B.length := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    unfold tile ext at *
    rw [List.filter_cons,List.filter_cons]
    by_cases b : nib j p.1 = 0
    · rw [if_neg (show ¬ (nib j p.1 != 0) from fun k => bne_iff_ne.mp k b),if_pos (beq_iff_eq.mpr b),List.map_cons,List.length_cons,List.length_cons];omega
    rw [if_pos (bne_iff_ne.mpr b),if_neg (show ¬(nib j p.1 == 0) from fun k => b (beq_iff_eq.mp k)),List.map_cons,List.length_cons,List.length_cons];omega

theorem toBit (y : Mask) (v : i ∈ List.range 4) :
    (nib j y).getLsbD i = y.getLsbD (j+8*i) := by
  have n := List.mem_range.mp v
  have a : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases a with rfl|rfl|rfl|rfl <;> simp [nib] <;> bv_decide

theorem readOff (v : i ∈ List.range 4)
    (lin : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (z : f 0 = 0)
    (pure : ∀ x ∈ primary B, nib j x ≠ 0 → f x = 0) :
    readBit (ext j f B) i = f (rowAt B (j+8*i)) := by
  induction B with
  | nil => exact z.symm
  | cons p B ih =>
    have ih' := ih (fun _ m => pure _ (List.mem_cons_of_mem _ m))
    change _ = f ((if p.2.getLsbD (j+8*i) then p.1 else 0) ^^^ rowAt B (j+8*i))
    rw [lin,←ih']
    unfold ext;rw [List.filter_cons];split
    · rw [List.map_cons]
      change ((if (nib j p.2).getLsbD i then f p.1 else 0) ^^^ readBit _ i) = _
      rw [toBit p.2 v]
      split
      · rfl
      rw [z]
    next a =>
      have e := pure p.1 List.mem_cons_self (fun t => a (beq_iff_eq.mpr t))
      split
      · rw [e];simp
      rw [z];simp

theorem tileND (h : j ∈ positions) (d : (primary B).Nodup)
    (p : ∀ x ∈ primary B, nib j x ≠ 0 → localTo j x) :
    ((tile j j B).map Prod.fst).Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons x B ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    have t := ih b (fun _ m => p _ (List.mem_cons_of_mem _ m))
    rw [tile,List.filter_cons];split
    next z =>
      apply List.nodup_cons.mpr
      refine ⟨?_,t⟩
      intro m
      obtain ⟨y,k,e⟩ := List.mem_map.mp m
      obtain ⟨w,u,rfl⟩ := List.mem_map.mp k
      obtain ⟨v,r⟩ := List.mem_filter.mp u
      have s : w.1 ∈ primary B := List.mem_map_of_mem (f:=Prod.fst) v
      have l := extract j h w.1 x.1 e
      rw [show w.1 &&& stripe j = w.1 from p _ (List.mem_cons_of_mem _ s) (bne_iff_ne.mp r),
          show x.1 &&& stripe j = x.1 from p _ List.mem_cons_self (bne_iff_ne.mp z)] at l
      exact a (l ▸ s)
    exact t

def targets (j : Nat) (f : Mask → V) :=
  f (rowAt (col j) (j+8*0)) = 51 ∧ f (rowAt (col j) (j+8*1)) = 102 ∧
  f (rowAt (col j) (j+8*2)) = 76 ∧ f (rowAt (col j) (j+8*3)) = 25

theorem forceEleven (s : special j) (k : Ordered L) (o : got L)
    (lin : ∀ a b, f (a ^^^ b) = f a ^^^ f b) (z : f 0 = 0) (t : targets j f)
    (a : ∀ x ∈ J, nib j x ≠ 0 → localTo j x ∧ x ∈ I ∧ f x = 0)
    (b : ∀ x ∈ J, nib j x = 0 → Known L (f x))
    (m : book j I ∈ Back.nearSet) (w : containsAll J G)
    (y : primary (col j) ⊆ G.map val ++ J)
    (v : Strip.L Kind.first (book j I) + G.length ≤ 11) : 11 ≤ L.length := by
  obtain ⟨C,D,h,n,u⟩ := factor w y
  rw [show (col j).length = 4 by rfl] at u
  have eq : mat (tile j j C) = sameBit := by
    rw [see,← (facts j (here s)).1]
    unfold view;rw [h.mat,h.mat,h.mat,h.mat]
  let r := book j (D.map val ++ side (col j))
  have cv : cover (book j I) r (tile j j C) := by
    intro x m
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,e⟩ := List.mem_filter.mp l
    exact ⟨booked j (a _ (h.src (List.mem_map_of_mem (f:=Prod.fst) l)) (bne_iff_ne.mp e)).2.1,
      booked j (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have d := tileND (here s) n (fun _ m e => (a _ (h.src m) e).1)
  obtain ⟨q,g⟩ := priceA m eq (nonzero _ _ _) d cv
  have c : cost r ≤ D.length := by
    have u := charges h.run j
    rw [(facts j (here s)).2.2.2.1,Nat.add_zero] at u;exact u
  have l := splitSize j f C
  apply useFour k o (A:=ext j f C) (r:=r) _ _ (by omega) (by intro e;apply g;omega)
  · have p (i : Nat) (e : i ∈ List.range 4) :
        readBit (ext j f C) i = f (rowAt (col j) (j+8*i)) := by
      rw [sameRows h.mat]
      exact readOff e lin z (fun _ m l => (a _ (h.src m) l).2.2)
    rw [serves,p 0 (by decide),p 1 (by decide),p 2 (by decide),p 3 (by decide)]
    exact t
  intro x m
  obtain ⟨p,l,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,e⟩ := List.mem_filter.mp l
  exact ⟨b _ (h.src (List.mem_map_of_mem (f:=Prod.fst) l)) (beq_iff_eq.mp e),
    booked j (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
end MC.Cut.Strip.Right
