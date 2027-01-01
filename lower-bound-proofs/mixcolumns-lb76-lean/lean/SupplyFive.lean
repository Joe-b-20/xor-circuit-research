import SupplyMerge
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
variable {G Q : List Gate} {I J S : Word} {A : Terms} {r : Dict} {d : Nat}

def five (S : Word) :=
   ∃ A : Terms, ∃ r : Dict, hit A ∧ (∀ t ∈ A, t.2 ∈ S ∧ inside t.1 r) ∧
     A.length ≤ 5 ∧ (A.length = 5 → narrow r)

theorem exclude (w : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (hi : small I 7) (lo : small I 2)
    (z0 : (0:Mask) ∈ I) (f : five (G.map val ++ I)) : 14 ≤ G.length := by
  apply Nat.le_of_not_gt;intro e
  obtain ⟨A,r,h,k,l,g⟩ := f
  have n := noFour w o p hi lo (by omega) z0 h (fun t m => (k _ m).1)
  have ev : ∀ t ∈ A, even t.1 := by
    intro t m
    apply Classical.byContradiction;intro b
    have t0 := List.perm_cons_erase m
    have v := shiftHit (permHit t0 h) t.1
    have u : hit ((A.erase t).map (adjust t.1)) := by
      intro i j
      rw [←v _ j,List.map_cons]
      have d : (adjust t.1 t).1 = 0 := by simp [adjust,b]
      change _ = ((if (adjust t.1 t).1.getLsbD i then _ else 0) ^^^
        read ((A.erase t).map (adjust t.1)) i) &&& imageMask
      rw [d];simp
    have m1 := noFour w o p hi lo (by omega) z0 u (by
      intro x a
      obtain ⟨y,q,rfl⟩ := List.mem_map.mp a
      exact (k y (t0.symm.subset (List.mem_cons_of_mem _ q))).1)
    rw [List.length_map] at m1
    have y := t0.length_eq;rw [List.length_cons] at y;omega
  obtain ⟨H,u,t,v⟩ := mergeFive h k (List.mem_append.mpr (.inr z0)) (g (by omega)) (by omega) ev
  have y := appendRun w t
  have z : ready I (H ++ G) := by
    rw [ready,List.map_append,List.append_assoc]
    exact ⟨fun _ h => List.mem_append.mpr (.inr (o h)),v⟩
  have := oneSide y z p hi
  rw [List.length_append] at this;omega

theorem tightPrice : ∀ r : Dict, cost r ≤ R Kind.first r → narrow r := by native_decide
theorem fiveFrom (w : containsAll J Q) (out : primary (col 4) ⊆ Q.map val ++ J)
    (a : ∀ x ∈ I, Pure x) (s : Permits I J 4)
    (b : ∀ x ∈ J, nib 4 x = 0 → x ∈ S)
    (v : L Kind.first (book 4 I) + Q.length ≤ 10+d)
    (m : d ≤ 1 ∨ d = 2 ∧ book 4 I ∈ Back.nearSet) : five S := by
  obtain ⟨C,D,h,n,u⟩ := factor w out
  rw [show (col 4).length = 4 by rfl] at u
  have t : ∀ x ∈ primary C, nib 4 x ≠ 0 → localTo 4 x ∧ x ∈ I := by
    intro x p l
    rcases s _ (h.src p) with e|e
    · exact ⟨a _ e _ (by decide) l,e⟩
    rw [(freeAt (j:=4) (.inr rfl)).2.1] at e
    exact (l (vanish (by decide) e)).elim
  have eq : mat (tile 4 4 C) = sameBit := by
    rw [see,← (facts 4 (by decide)).1]
    unfold view;rw [h.mat,h.mat,h.mat,h.mat]
  let r := book 4 (D.map val ++ side (col 4))
  have cv : cover (book 4 I) r (tile 4 4 C) := by
    intro x m
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,e⟩ := List.mem_filter.mp l
    exact ⟨booked 4 (t _ (List.mem_map_of_mem (f:=Prod.fst) l) (bne_iff_ne.mp e)).2,
      booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have nd := tileND (j:=4) (by decide) n (fun _ p l => (t _ p l).1)
  have c : cost r ≤ D.length := by
    have y := charges h.run 4
    rw [(facts 4 (by decide)).2.2.2.1,Nat.add_zero] at y;exact y
  have k : (tile 4 4 C).length + (terms C).length = C.length := by
    simpa only [ext,terms,List.length_map] using splitSize 4 point C
  have p0 : (terms C).length ≤ 5 ∧ ((terms C).length = 5 → narrow r) := by
    rcases m with y|⟨y,p⟩
    · have a1 := sound (verified Kind.first) (growing Kind.first) eq (nonzero _ _ _) nd cv
      have a2 := (budgets r).2.2.2.1
      simp only [price,due] at a1
      exact ⟨by omega,fun h => tightPrice r (by omega)⟩
    obtain ⟨l,f⟩ := priceA p eq (nonzero _ _ _) nd cv
    exact ⟨by omega,fun h => f (by omega)⟩
  have rows : Supply.hit (terms C) := by
    intro i m
    rw [rows4 i m (fun _ p l => (t _ p l).1),sameRows h.mat]
  refine ⟨_,r,rows,?_,p0⟩
  intro x l
  obtain ⟨p,f,rfl⟩ := List.mem_map.mp l
  obtain ⟨l,e⟩ := List.mem_filter.mp f
  exact ⟨b _ (h.src (List.mem_map_of_mem (f:=Prod.fst) l)) (beq_iff_eq.mp e),
    booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
#print axioms exclude
end MC.Cut.Strip.Supply
