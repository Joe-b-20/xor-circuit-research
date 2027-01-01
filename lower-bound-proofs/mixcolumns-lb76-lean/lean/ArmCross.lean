import ArmTest
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {F T : List Gate} {t : Bool} {U V : Word} {e a : Int} {i : Nat}
variable {h k l m x y z : Mask}

theorem diff (t : Bool) (i : Nat) : nextSite t i ≠ i := by
  cases t <;> simp only [nextSite,Bool.false_eq_true,if_true,if_false] <;> omega

theorem heard (p : Duality t F T U) (q : Duality (!t) T F V)
    (s : Twins t F h k) (d : Rich (!t) T z)
    (j : site t h = site (!t) z ∨ site t h = nextSite t (site (!t) z)) :
    claimed t (duo t h k) z := by
  have b := List.all_eq_true.mp (sound t) _ (s.mem p)
  have f := (fullSpec ((repLimit q.ok.1 q.fr d.1).2 d.2)).1
  unfold hears at b
  rw [roster_eq,index_eq] at b
  have r := List.all_eq_true.mp b _ f
  change ((loc t (duo t h k) != site (!t) z && loc t (duo t h k) != nextSite t (site (!t) z))
    || claimed t (duo t h k) z) = true at r
  rw [loc_duo] at r
  exact (Bool.or_eq_true_iff.mp r).resolve_left fun c => by
    obtain ⟨c1,c2⟩ := Bool.and_eq_true_iff.mp c
    exact j.elim (bne_iff_ne.mp c1) (bne_iff_ne.mp c2)

/-- Two successive pairs of full helpers exclude even one helper at
the intervening site of the other orientation. -/
theorem middle (p : Duality t F T U) (q : Duality (!t) T F V)
    (r : 2 ≤ pop t F i) (s : 2 ≤ pop t F (nextSite t i)) :
    pop (!t) T i = 0 := by
  obtain ⟨h,k,g,u⟩ := (perPosition p i).2 r
  obtain ⟨l,m,d,v⟩ := (perPosition p _).2 s
  apply missing
  intro z a w
  have y := heard p q g a (.inl (u.trans w.symm))
  have f := heard p q d a (.inr (by rw [v,w]))
  have b := p.used a.1
  apply diff t i
  rcases Bool.or_eq_true_iff.mp f with f|f
  · exact v.symm.trans ((fixed p g d.left b y f).trans u)
  · exact v.symm.trans (d.same.trans ((fixed p g d.right b y f).trans u))

theorem twice (p : Duality t F T U) (r : Rich t F h) (s : Rich t F k) (ne : h ≠ k)
    (b : (bucket t h).flatten.contains x) (c : (bucket t k).flatten.contains x) :
    2 ≤ degreeAt F x := by
  apply Nat.le_trans _ (bound p x)
  have a : h ∈ rich t F := List.mem_filter.mpr ⟨r.1,beq_iff_eq.mpr r.2⟩
  have d : k ∈ rich t F := List.mem_filter.mpr ⟨s.1,beq_iff_eq.mpr s.2⟩
  apply subLen (xs:=[h,k]) (by simp [ne])
  intro z u
  rcases List.mem_cons.mp u with rfl|u
  · exact List.mem_filter.mpr ⟨a,b⟩
  obtain rfl := List.mem_singleton.mp u
  exact List.mem_filter.mpr ⟨d,c⟩

theorem outside (p : Duality t F T U) (q : Duality (!t) T F V)
    (s : Twins t F h k) (d : Twins (!t) T l m)
    (y : claimed t (duo t h k) l) (z : claimed t (duo t h k) m)
    (b : trap t (duo t h k) (duo (!t) l m))
    (j : ∀ w ∈ boundaryPairs, 2 ≤ degreeAt F (channel t w) →
        2 ≤ degreeAt T (channel (!t) w) → False) :
    pop t F (nextSite t (site t h)) = 0 := by
  apply missing
  intro x a v
  have ne : site t x ≠ site t h := v ▸ diff t (site t h)
  have f := (fullSpec ((repLimit p.ok.1 p.fr a.1).2 a.2)).1
  unfold trap at b
  rw [roster_eq,index_eq] at b
  have u := List.all_eq_true.mp b _ f
  change (site t x != nextSite t (loc t (duo t h k)) || responds t (bucket t x) l ||
    responds t (bucket t x) m || boundaryPairs.any fun w =>
      ((bucket t h).flatten.contains (channel t w) || (bucket t k).flatten.contains (channel t w)) &&
      (bucket t x).flatten.contains (channel t w) &&
      hit (duo (!t) l m) (channel (!t) w)) = true at u
  rw [loc_duo,← v,bne_self_eq_false,Bool.false_or] at u
  rcases Bool.or_eq_true_iff.mp u with r|r
  · rcases Bool.or_eq_true_iff.mp r with g|g
    · exact ne (fixed p s a (p.used d.left.1) y g)
    · exact ne (fixed p s a (p.used d.right.1) z g)
  obtain ⟨w,e,r⟩ := List.any_eq_true.mp r
  obtain ⟨c,o⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨i,kx⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨u1,u2⟩ := Bool.and_eq_true_iff.mp o
  apply j w e _ (twice q d.left d.right d.ne u1 u2)
  rcases Bool.or_eq_true_iff.mp i with b1|b2
  · exact twice p a s.left (fun h => ne (congrArg (site t) h)) kx b1
  · exact twice p a s.right (fun h => ne ((congrArg (site t) h).trans s.same.symm)) kx b2
#print axioms MC.Demand.middle
#print axioms MC.Demand.outside
end MC.Demand
