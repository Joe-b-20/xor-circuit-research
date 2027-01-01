import SupplyResult
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
variable {G : List Gate} {I : Word} {x : Mask}

def has4 (r : Dict) := (840 ||| r) = r
instance (r : Dict) : Decidable (has4 r) := inferInstanceAs (Decidable (_ = r))
def unitRate (l r : Dict) := if l ≠ 0 ∨ has4 r then 5 else 0
theorem unitUp : Up unitRate := by
  intro l r a b s t
  unfold unitRate
  split
  next m =>
    have n : a ≠ 0 ∨ has4 b := by
      rcases m with h|h
      · exact .inl fun e => h (by simpa [e] using s)
      exact .inr (by unfold has4 at *;rw [← t,←BitVec.or_assoc,h])
    rw [if_pos n];omega
  exact Nat.zero_le _

theorem ownZero (p : basic I) : book 3 I = 0 := by
  have y (x : Mask) (m : x ∈ I) : flag (nib 3 x) = 0 := by
    have a := p.2 3 (by decide) x m
    have b := p.2 11 (by decide) x m
    have c := p.2 19 (by decide) x m
    have d := p.2 27 (by decide) x m
    have h : nib 3 x = 0 ∨ nib 3 x = 1 ∨ nib 3 x = 2 ∨ nib 3 x = 4 ∨ nib 3 x = 8 := by
      simp only [nib,unit] at *;bv_decide
    rcases h with h|h|h|h|h <;> rw [h] <;> decide
  clear p
  induction I with
  | nil => rfl
  | cons x I ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp y
    change flag _ ||| book 3 I = _
    rw [a,ih b];rfl

theorem thirteen (w : containsAll I G) (out : primary (col 3) ⊆ G.map val ++ I)
    (pure : basic I) : 13 ≤ G.length := by
  obtain ⟨B,D,f,d,n⟩ := factor w out
  rw [show (col 3).length = 4 from rfl] at n
  have p := fun x u => pure.1 x (f.src u)
  let r := book 3 (D.map val ++ side (col 3))
  have cv (i : Nat) : cover (book i I) r (tile i 3 B) := by
    intro t u
    obtain ⟨a,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked 3 (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i 3 B) = view i 3 (col 3) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  have h : 3 ∈ positions := by decide
  obtain ⟨a,b,c,z,_,_⟩ := facts 3 h
  have size : (tile 3 3 B).length + (tile 2 3 B).length + (tile 7 3 B).length + cost r ≤
      G.length+4 := by
    have l := charges f.run 3
    rw [z,Nat.add_zero] at l
    change cost r ≤ D.length at l
    have y := sparse h p
    unfold uses lanes at y
    simp only [show Cut.extra 3 by decide,if_true,show prev 3 = 2 by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y;omega
  have n0 := sound (verified Kind.free) (growing Kind.free) ((eq 3).trans a)
    (nonzero _ _ _) (distinct h d p) (cv 3)
  have q := sound (show certified unitRate 5 sameBit from by native_decide) unitUp
    ((eq 3).trans a) (nonzero _ _ _) (distinct h d p) (cv 3)
  have e2 : view 2 3 (col 3) = nextBit := b
  have n1 := sound (verified Kind.start) (growing Kind.start) ((eq 2).trans e2)
    (nonzero _ _ _) (distinct (by decide) d p) (cv 2)
  have n2 := sound (verified Kind.start) (growing Kind.start) ((eq 7).trans (c (by decide)))
    (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
  have l := budgets (book 3 I)
  have l2 := budgets (book 2 I)
  have l7 := budgets (book 7 I)
  have v := budgets r
  have pr : ∀ r : Dict, R Kind.start r ≤ 1 ∧ (has4 r → 6 + R Kind.start r ≤ cost r) ∧
      R Kind.first r + R Kind.start r ≤ cost r := by native_decide
  have k := pr r
  have n3 := sound (verified Kind.first) (growing Kind.first) ((eq 3).trans a)
    (nonzero _ _ _) (distinct h d p) (cv 3)
  simp only [price,due] at n0 n1 n2 n3
  rw [ownZero pure,show L Kind.first 0 = 0 by native_decide] at n3
  rw [ownZero pure,unitRate] at q
  split at q
  next g => have := k.2.1 (g.resolve_left (by simp));omega
  omega
#print axioms thirteen
end MC.Cut.Strip.Supply
