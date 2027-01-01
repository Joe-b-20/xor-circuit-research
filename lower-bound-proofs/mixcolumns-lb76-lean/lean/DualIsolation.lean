import DualLink
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 4400000
set_option maxRecDepth 6500
variable {t : Bool} {F T : List Gate} {U V : Word} {h k l m x z : Mask} {e a : Int}

def shuts (t : Bool) (P : Duo) :=
  (fullRows (core (!t))).all fun w =>
    (place (!t) w.2 != loc t P || responds (!t) w.2 P.1.1 || responds (!t) w.2 P.2.1)

def sealedOff (v : Duo × Duo) :=
  loc false v.1 == loc true v.2 || (shuts false v.1 && shuts true v.2)

theorem checkedIsolation : graph.all sealedOff := by native_decide

def claimed (t : Bool) (P : Duo) (z : Mask) :=
  responds t P.1.2 z || responds t P.2.2 z

theorem claims {P Q : Duo} (i : matched P Q) :
    claimed false P Q.1.1 ∧ claimed false P Q.2.1 ∧
    claimed true Q P.1.1 ∧ claimed true Q P.2.1 := by
  simp only [matched,bothWays,claimed,Bool.and_eq_true,Bool.or_eq_true] at *
  rcases i with ⟨⟨u,v⟩,w,y⟩|⟨⟨u,v⟩,w,y⟩
  · exact ⟨.inl u,.inr w,.inl v,.inr y⟩
  · exact ⟨.inr w,.inl u,.inr v,.inl y⟩

theorem fixed (p : Duality t F T U) (s : Twins t F h k) (d : Rich t F x)
    (i : z ∈ U) (b : claimed t (duo t h k) z) (u : responds t (bucket t x) z) :
    site t x = site t h := by
  rcases Bool.or_eq_true_iff.mp b with a|a
  · rw [unique p d s.left i u a]
  · rw [unique p d s.right i u a,s.same]

theorem empty (p : Duality t F T U) (s : Twins t F h k)
    (d : Twins (!t) T l m) (b : claimed t (duo t h k) l) (c : claimed t (duo t h k) m)
    (w : shuts (!t) (duo (!t) l m)) (ne : site t h ≠ site (!t) l)
    (a : Rich t F x) : site t x ≠ site (!t) l := by
  intro eq
  have u := (fullSpec ((repLimit p.ok.1 p.fr a.1).2 a.2)).1
  unfold shuts at w
  rw [Bool.not_not] at w
  have z := List.all_eq_true.mp w _ u
  have y : loc (!t) (duo (!t) l m) = site (!t) l := by
    unfold loc;rw [cache_eq];rfl
  change ((site t x != loc (!t) (duo (!t) l m)) || responds t (bucket t x) l ||
    responds t (bucket t x) m) = true at z
  rw [y,eq,bne_self_eq_false,Bool.false_or] at z
  apply ne
  rcases Bool.or_eq_true_iff.mp z with i|i
  · exact (fixed p s a (p.used d.left.1) b i).symm.trans eq
  · exact (fixed p s a (p.used d.right.1) c i).symm.trans eq

theorem isolated (r : Stable F T e a) (s : Twins false F h k) (d : Twins true T l m)
    (i : linked (site false h) (site true l)) (ne : site false h ≠ site true l) :
    (∀ x, Rich false F x → site false x ≠ site true l) ∧
    (∀ x, Rich true T x → site true x ≠ site false h) := by
  obtain ⟨U,V,p,q⟩ := paired r
  obtain ⟨_,_,matchQ⟩ := accepts r s d i
  have j : edge (duo false h k) (duo true l m) := by
    rw [edge,loc_duo,loc_duo];exact Bool.and_eq_true_iff.mpr ⟨i,passes r s d⟩
  have inside : (duo false h k,duo true l m) ∈ graph := List.mem_flatMap.mpr
    ⟨_,s.mem p,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨d.mem q,j⟩,rfl⟩⟩
  have off := List.all_eq_true.mp checkedIsolation _ inside
  change ((loc false (duo false h k) == loc true (duo true l m)) ||
    (shuts false (duo false h k) && shuts true (duo true l m))) = true at off
  rw [loc_duo,loc_duo] at off
  have z := (Bool.or_eq_true_iff.mp off).resolve_left (fun w => ne (beq_iff_eq.mp w))
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨b,c,g,y⟩ := claims matchQ
  exact ⟨fun _ => empty p s d b c w ne,fun _ => empty q d s g y v (Ne.symm ne)⟩
#print axioms MC.Dual.isolated
end MC.Dual
