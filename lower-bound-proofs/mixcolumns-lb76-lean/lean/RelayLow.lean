import RelayStrip
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
/-- Even if all combinations at stripe 7 are free, group 0 takes ten gates
from units at stripe 0. -/
theorem tenAtZero (w : containsAll I G) (out : primary (col 0) ⊆ G.map val ++ I)
    (pure : ∀ x ∈ I, Pure x ∧ (x ∈ inputs ∨ x &&& stripe 0 = 0)) : 10 ≤ G.length := by
  have empty : MC.Cut.book 0 I = 0 := by
    have each (x) (m : x ∈ I) : flag (nib 0 x) = 0 := by
      rcases (pure _ m).2 with k|k
      · have z : inputs.all (fun x => flag (nib 0 x) == 0) := by native_decide
        exact beq_iff_eq.mp (List.all_eq_true.mp z _ k)
      rw [nibEmpty (by decide : 0 ∈ positions) k];decide
    clear w out pure
    induction I with
    | nil => rfl
    | cons x I ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp each
      change flag _ ||| MC.Cut.book 0 I = _
      rw [a,ih b];rfl
  obtain ⟨B,D,f,d,n⟩ := factor w out
  rw [show (col 0).length = 4 from rfl] at n
  have p := fun x u => (pure x (f.src u)).1
  let r := MC.Cut.book 0 (D.map val ++ Reverse.side (col 0))
  have cv (i : Nat) : cover (MC.Cut.book i I) r (tile i 0 B) := by
    intro t u
    obtain ⟨a,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked 0 (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i 0 B) = Cut.view i 0 (col 0) := by
    rw [see];unfold Cut.view;rw [f.mat,f.mat,f.mat,f.mat]
  have h : 0 ∈ positions := by decide
  obtain ⟨a,b,_,z,_,_⟩ := facts 0 h
  have size : (tile 0 0 B).length + (tile 7 0 B).length + cost r ≤ G.length+4 := by
    have l := charges f.run 0
    rw [z,Nat.add_zero] at l
    change cost r ≤ D.length at l
    have y := sparse h p
    unfold uses lanes at y
    simp only [show ¬Cut.extra 0 by decide,show prev 0 = 7 by decide,
      List.map_cons,List.sum_cons] at y;omega
  have n1 := sound (verified Kind.first) (growing Kind.first) ((eq 0).trans a)
    (nonzero _ _ _) (distinct h d p) (cv 0)
  have e : Cut.view 7 0 (col 0) = nextBit := b
  have n2 := sound (verified Kind.start) (growing Kind.start) ((eq 7).trans e)
    (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
  have v := budgets r
  simp only [price,due] at n1 n2
  rw [empty,show L Kind.first 0 = 0 by native_decide] at n1
  rw [(budgets _).2.2.1] at n2;omega

theorem groupCosts (p : Valid F) :
    14 ≤ budgetPair F 0 ∧ 17 ≤ budgetPair F 3 := by
  constructor
  · obtain ⟨H,w,o,v⟩ := stripHigh (r:=0) (.inl rfl) p
    have := tenAtZero w o (fun _ m => sourcePair (.inl rfl) m);omega
  obtain ⟨H,w,o,v⟩ := stripHigh (r:=3) (.inr rfl) p
  have b : Supply.basic (startPair F 3) := by
    refine ⟨fun _ m => (sourcePair (.inr rfl) m).1,?_⟩
    intro i a x m u
    rcases (sourcePair (.inr rfl) m).2 with l|l
    · have z : ∀ i ∈ [3,11,19,27], inputs.all fun x => !x.getLsbD i || x == unit i :=
        by native_decide
      simpa [u] using (List.all_eq_true.mp (z i a) x l)
    have z : ∀ i ∈ [3,11,19,27], (stripe 3).getLsbD i := by decide
    have := congrArg (fun y : Mask => y.getLsbD i) l
    simp [z i a,u] at this
  have := Supply.thirteen w o b;omega

end
end MC.Cut.Strip.Fold
