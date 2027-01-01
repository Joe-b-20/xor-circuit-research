import DualLink
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3700000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {U : Word} {i : Nat}

noncomputable def groupAt (t : Bool) (F : List Gate) (i : Nat) :=
  (rich t F).filter fun h => site t h == i
noncomputable def pop (t : Bool) (F : List Gate) (i : Nat) := (groupAt t F i).length

theorem inGroup {h : Mask} (m : h ∈ groupAt t F i) : Rich t F h ∧ site t h = i :=
  ⟨active (List.mem_filter.mp m).1,beq_iff_eq.mp (List.mem_filter.mp m).2⟩

theorem missing (s : ∀ h, Rich t F h → site t h ≠ i) : pop t F i = 0 := by
  have j : groupAt t F i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x m
    exact s x (inGroup m).1 (inGroup m).2
  rw [pop,j];rfl

theorem perPosition (p : Duality t F T U) (i : Nat) :
    pop t F i ≤ 2 ∧ (2 ≤ pop t F i → ∃ h k, Twins t F h k ∧ site t h = i) := by
  have d : (groupAt t F i).Nodup := (((ndOdd p.fr).filter _).filter _).filter _
  have g (x) (m : x ∈ groupAt t F i) := inGroup m
  unfold pop
  generalize groupAt t F i = L at g d ⊢
  match L with
  | [] | [_] => simp
  | h::k::V =>
    obtain ⟨a,u⟩ := g h (by simp)
    obtain ⟨b,v⟩ := g k (by simp)
    have ne : h ≠ k := fun e => (List.nodup_cons.mp d).1 (by simp [e])
    constructor
    · apply subLen (ys:=[h,k]) d
      intro w m
      obtain ⟨c,y⟩ := g w m
      have R := c.2
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using
        (pairRule p.ok.1 p.fr a b ne u v).2 w c.1 y (by omega)
    intro _
    rcases BitVec.lt_trichotomy h k with lt|eq|gt
    · exact ⟨h,k,⟨a,b,lt,u.trans v.symm⟩,u⟩
    · exact False.elim (ne eq)
    · exact ⟨k,h,⟨b,a,gt,v.trans u.symm⟩,v⟩

private theorem sumCounts {L S : List Nat} (nd : S.Nodup) (s : L ⊆ S) :
    (S.map L.count).sum = L.length := by
  induction L with
  | nil => simp;induction S <;> simp_all
  | cons x L ih =>
    obtain ⟨m,g⟩ := List.cons_subset.mp s
    have add (A : List Nat) :
        (A.map (x::L).count).sum = A.count x + (A.map L.count).sum := by
      induction A with
      | nil => rfl
      | cons y A it =>
        by_cases e : x = y
        · subst x;simp [List.count_cons] at it ⊢;omega
        simp [List.count_cons,e,Ne.symm e] at it ⊢;omega
    rw [add,nd.count,if_pos m,ih g,List.length_cons,Nat.add_comm]

theorem sumPop (p : Duality t F T U) :
    ((sites t).map (pop t F)).sum = (rich t F).length := by
  have d : (sites t).Nodup := by cases t <;> decide
  have sub : (rich t F).map (site t) ⊆ sites t := by
    intro j m
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp m
    exact located p.ok.1 p.fr (active h)
  have eq : pop t F = ((rich t F).map (site t)).count := by
    funext i
    rw [List.count_eq_length_filter,List.filter_map,List.length_map];rfl
  rw [eq,sumCounts d sub,List.length_map]
#print axioms MC.Dual.perPosition
end MC.Dual
