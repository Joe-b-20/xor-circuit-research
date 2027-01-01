import DualPrivate
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {U : Word} {h k z : Mask} {A B C D : Word}

def diff (d e : Test) (x : Mask) := d x ^^ e x

theorem splitMass (p : Duality t F T U) (d e : Test) :
    mass (!t) T d + mass (!t) T e =
    mass (!t) T (diff d e) + 2*mass (!t) T (fun x => d x && e x) := by
  rw [p.bill,p.bill,p.bill,p.bill]
  clear p
  induction U with
  | nil => rfl
  | cons x U ih =>
    cases a : d x <;> cases b : e x <;>
      simp only [List.filter_cons,show diff d e x = (d x ^^ e x) from rfl,
        a,b,Bool.and_true,Bool.false_and,Bool.true_and,Bool.xor_true,Bool.xor_false,
        Bool.not_true,Bool.not_false,if_true,if_false,Bool.false_eq_true,List.length_cons] <;> omega

theorem distance (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D) (n : h ≠ k) :
    let d := mass (!t) T (diff (test2 t A B) (test2 t C D))
    d = 8 ∨ (d = 6 ∧ h ^^^ k ∈ pairs (core t)) := by
  have x := splitMass p (test2 t A B) (test2 t C D)
  rw [a.bill p,b.bill p] at x
  change 4 + 4 = _ + 2 * mass (!t) T (meet t A B C D) at x
  have y := overlap p a b n
  dsimp only
  by_cases i : 0 < mass (!t) T (meet t A B C D)
  · exact .inr ⟨by omega,overlapLabel p a b n i⟩
  exact .inl (by omega)

def combine (t : Bool) (L : List Choice3) (z : Mask) :=
  L.foldr (fun w b => check t w z ^^ b) false

theorem aloneParity {w : Choice3} (a : AloneAt t F w z) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ u ∈ L, Valid t F u) (m : w ∈ L) :
    combine t L z = true := by
  induction L with
  | nil => simp at m
  | cons u L ih =>
    obtain ⟨ne,d⟩ := List.nodup_cons.mp nd
    change (check t u z ^^ combine t L z) = true
    rcases List.mem_cons.mp m with rfl|i
    · have all : ∀ v ∈ L, check t v z = false := by
        intro v i
        exact other a (ok v (List.mem_cons_of_mem _ i)) (fun e => ne (List.mem_map.mpr ⟨v,i,e⟩))
      have zero (S : List Choice3) (j : ∀ v ∈ S, check t v z = false) :
          combine t S z = false := by
        induction S with
        | nil => rfl
        | cons l S k =>
          change (check t l z ^^ combine t S z) = false
          rw [j _ List.mem_cons_self,k (fun v i => j _ (List.mem_cons_of_mem _ i))];rfl
      rw [zero L all,Bool.xor_false]
      exact a.1
    have e := other a (ok _ List.mem_cons_self) (fun r => ne (List.mem_map.mpr ⟨w,i,r.symm⟩))
    rw [e,Bool.false_xor]
    exact ih d (fun v i => ok _ (List.mem_cons_of_mem _ i)) i

/-- Each nonempty subfamily is separated, with quantitative distance. -/
theorem expansion (p : Duality t F T U) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ w ∈ L, Valid t F w) :
    2 * L.length ≤ mass (!t) T (combine t L) :=
  batch p L nd ok fun _ m _ a => aloneParity a L nd ok m
#print axioms MC.Dual.distance
#print axioms MC.Dual.expansion
end MC.Dual
