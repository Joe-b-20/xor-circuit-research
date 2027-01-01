import ArmCross
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 4200000
set_option maxRecDepth 6200
variable {F T : List Gate} {e a : Int} {i : Nat}

/-- At a common site, two pairs also force isolation. -/
theorem parallel (s : Stable F T e a) (i : Nat) :
    pop false F i + pop true T i ≤ 3 ∨
    (pop false F (nextSite false i) = 0 ∧ pop true T (nextSite true i) = 0) := by
  obtain ⟨_,_,p,q⟩ := paired s
  obtain ⟨u,w⟩ := perPosition p i
  obtain ⟨v,r⟩ := perPosition q i
  by_cases f : pop false F i + pop true T i ≤ 3
  · exact .inl f
  obtain ⟨h,k,c,lh⟩ := w (by omega)
  obtain ⟨l,m,d,ll⟩ := r (by omega)
  have j : linked (site false h) (site true l) := by simp [Dual.linked,lh,ll]
  obtain ⟨_,_,mq⟩ := accepts s c d j
  have ok : edge (duo false h k) (duo true l m) := by
    rw [Dual.edge,loc_duo,loc_duo];exact Bool.and_eq_true_iff.mpr ⟨j,passes s c d⟩
  have inside : (duo false h k,duo true l m) ∈ graph := List.mem_flatMap.mpr
    ⟨_,c.mem p,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨d.mem q,ok⟩,rfl⟩⟩
  have g := List.all_eq_true.mp seals _ inside
  change ((loc false (duo false h k) != loc true (duo true l m)) ||
    (trap false (duo false h k) (duo true l m) && trap true (duo true l m) (duo false h k))) = true at g
  rw [loc_duo,loc_duo,lh,ll,bne_self_eq_false,Bool.false_or] at g
  obtain ⟨b1,b2⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨c1,c2,d1,d2⟩ := claims mq
  have m1 := outside p q c d c1 c2 b1 (by
    intro w z
    change 2 ≤ degreeAt F w.1 → 2 ≤ degreeAt T w.2 → False
    have := exactOne s z
    omega)
  have m2 := outside q p d c d1 d2 b2 (by
    intro w z
    change 2 ≤ degreeAt T w.2 → 2 ≤ degreeAt F w.1 → False
    have := exactOne s z
    omega)
  rw [lh] at m1
  rw [ll] at m2
  exact .inr ⟨m1,m2⟩

private theorem step (x y z : Nat) (l : x ≤ 2) (m : y ≤ 2) (r : z ≤ 2)
    (a : x+y ≤ 3 ∨ z = 0) (b : z+y ≤ 3 ∨ x = 0)
    (c : 2 ≤ x → 2 ≤ z → y = 0) : x+y+z ≤ 4 := by omega

theorem triples (s : Stable F T e a) (i : Nat) (hi : i < 7) :
    pop false F i + pop true T i + pop false F (i+1) ≤ 4 ∧
    pop true T (i+1) + pop false F (i+1) + pop true T i ≤ 4 := by
  obtain ⟨_,_,p,q⟩ := paired s
  have h : nextSite false i = i+1 := Nat.mod_eq_of_lt (by omega : i+1 < 8)
  have k : nextSite true (i+1) = i := by
    change (i+1+7)%8 = i
    omega
  have x := parallel s i
  have y := parallel s (i+1)
  have z := offset s i hi
  rw [h] at x
  rw [k] at y
  constructor
  · apply step _ _ _ (perPosition p _).1 (perPosition q _).1 (perPosition p _).1
      (x.imp_right And.left) (z.imp_right And.left)
    rw [← h]
    exact middle p q
  · apply step _ _ _ (perPosition q _).1 (perPosition p _).1 (perPosition q _).1
    · omega
    · omega
    have b := middle (i:=i+1) q p
    rw [k] at b
    exact b

theorem total (s : Stable F T e a) :
    (rich false F).length + (rich true T).length ≤ 18 := by
  obtain ⟨_,_,p,q⟩ := paired s
  have h1 := (triples s 1 (by decide)).2
  have h4 := (triples s 4 (by decide)).2
  have h6 := (triples s 6 (by decide)).1
  simp only [Nat.reduceAdd] at h1 h4 h6
  have u := (perPosition p 0).1
  have v := (perPosition q 0).1
  have w := (perPosition q 3).1
  rw [← sumPop p,← sumPop q]
  simp only [sites,if_true,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]
  omega
#print axioms MC.Demand.total
end MC.Demand
