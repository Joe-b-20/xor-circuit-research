import DualTable
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 5500000
set_option maxRecDepth 6500
variable {t : Bool} {F T : List Gate} {U V : Word} {h k l m z : Mask} {e a : Int}

/-- Two full helpers at one site, written in numerical order. -/
structure Twins (t : Bool) (F : List Gate) (h k : Mask) : Prop where
  left : Rich t F h
  right : Rich t F k
  lt : h < k
  same : site t h = site t k

theorem Twins.ne (s : Twins t F h k) : h ≠ k := by
  intro i
  have w := s.lt
  rw [i] at w
  exact (BitVec.lt_irrefl k) w

theorem Twins.mem (s : Twins t F h k) (p : Duality t F T U) :
    duo t h k ∈ pool t := by
  have r := (repLimit p.ok.1 p.fr s.left.1).2 s.left.2
  have v := (repLimit p.ok.1 p.fr s.right.1).2 s.right.2
  have n := nonadjacent p.ok.1 p.fr s.ne r v
  refine List.mem_flatMap.mpr ⟨_,(fullSpec r).1,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
  refine List.mem_filter.mpr ⟨(fullSpec v).1,?_⟩
  change (decide (h < k) && site t h == site t k && !(pairs (core t)).contains (h ^^^ k)) = true
  simp [s.lt,s.same,n]

theorem Twins.off (s : Twins t F h k) (p : Duality t F T U) (i : z ∈ U) :
    conflict t (duo t h k) z = false := noBoth p s.left s.right s.ne i

theorem Twins.low (s : Twins t F h k) (p : Duality t F T U) (i : z ∈ core (!t))
    (w : conflict t (duo t h k) z) : degreeAt T z ≤ 1 := by
  have u : z ∉ U := by
    intro j
    exact Bool.false_ne_true ((s.off p j).symm.trans w)
  have o := p.count z
  rw [List.count_eq_zero_of_not_mem u,weight,if_pos i] at o
  omega

theorem passes (r : Stable F T e a) (s : Twins false F h k) (d : Twins true T l m) :
    compatible (duo false h k) (duo true l m) := by
  obtain ⟨U,V,p,q⟩ := paired r
  have x : l ∈ U := p.used d.left.1
  have y : m ∈ U := p.used d.right.1
  have z : h ∈ V := q.used s.left.1
  have o : k ∈ V := q.used s.right.1
  unfold compatible
  rw [Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  simp only [ne_eq,Bool.or_eq_true]
  rintro ((((i|i)|i)|i)|i)
  · exact Bool.false_ne_true ((s.off p x).symm.trans i)
  · exact Bool.false_ne_true ((s.off p y).symm.trans i)
  · exact Bool.false_ne_true ((d.off q z).symm.trans i)
  · exact Bool.false_ne_true ((d.off q o).symm.trans i)
  obtain ⟨b,j,v⟩ := List.any_eq_true.mp i
  obtain ⟨c,f⟩ := Bool.and_eq_true_iff.mp v
  have g := s.low p (Matching.sides j).2 c
  have t := d.low q (Matching.sides j).1 f
  have u := (Matching.pairing r j).2.2
  omega

theorem loc_duo (t : Bool) (h k : Mask) : loc t (duo t h k) = site t h := by
  unfold loc;rw [cache_eq];rfl

theorem accepts (r : Stable F T e a) (s : Twins false F h k) (d : Twins true T l m)
    (i : linked (site false h) (site true l)) :
    duo true l m ∈ front (duo false h k) ∧ duo false h k ∈ back (duo true l m) ∧
      matched (duo false h k) (duo true l m) := by
  obtain ⟨U,V,p,q⟩ := paired r
  have j : edge (duo false h k) (duo true l m) := by
    rw [edge,loc_duo,loc_duo];exact Bool.and_eq_true_iff.mpr ⟨i,passes r s d⟩
  have inside : (duo false h k,duo true l m) ∈ graph := List.mem_flatMap.mpr
    ⟨_,s.mem p,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨d.mem q,j⟩,rfl⟩⟩
  have u : duo true l m ∈ front (duo false h k) :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr rfl⟩,rfl⟩
  have g := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp census.1 _ (s.mem p))).2
  exact ⟨u,List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨inside,beq_iff_eq.mpr rfl⟩,rfl⟩,List.all_eq_true.mp g _ u⟩

private theorem one {α} {x : α} {L : List α} {b : Bool} (m : x ∈ L)
    (z : (L.length == (if b then 1 else 0)) = true) : L = [x] := by
  cases L with
  | nil => simp at m
  | cons y L =>
    have u := beq_iff_eq.mp z
    have v : L.length = 0 := by rw [List.length_cons] at u;split at u <;> omega
    rw [List.eq_nil_of_length_eq_zero v] at m ⊢
    simp at m;rw [m]

theorem forced (r : Stable F T e a) (s : Twins false F h k) (d : Twins true T l m)
    (i : site false h = site true l) :
    sameF (duo false h k) = [duo true l m] ∧ sameT (duo true l m) = [duo false h k] := by
  obtain ⟨U,V,p,q⟩ := paired r
  obtain ⟨x,y,_⟩ := accepts r s d (by simp only [linked,i,beq_self_eq_true,Bool.true_or])
  have b : (loc false (duo false h k) == loc true (duo true l m)) = true := by
    rw [loc_duo,loc_duo];exact beq_iff_eq.mpr i
  exact ⟨one (List.mem_filter.mpr ⟨x,b⟩)
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp census.1 _ (s.mem p))).1,
    one (List.mem_filter.mpr ⟨y,b⟩) (List.all_eq_true.mp census.2.1 _ (d.mem q))⟩
#print axioms MC.Dual.forced
end MC.Dual
