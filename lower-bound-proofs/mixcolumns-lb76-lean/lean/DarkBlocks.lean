import Vertex
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 4500000
noncomputable section
variable {t : Bool} {gs : List Gate} {h : Mask} {H : Word}

theorem darkBlock (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs)
    (mh : h ∈ helpers t gs) (z : rCount t gs h = 0) :
    uCount t gs h = 3 ∧ 1 ≤ slack t gs ∧
    (slack t gs = 1 → (edges t gs : Int) + 2 ≤ (if t then 36 else 48)) := by
  obtain ⟨L,sp⟩ := split ok fr mh s z
  have a := allowance ok fr b s
  have q := b.2.1
  have o := outsideSize t gs h
  have d := s.1 _ mh
  unfold degree at d
  have cross (k : Nat) (v : (k : Int) + slack t gs + 1 ≤ uCount t gs h) :=
    countCross fr sp v
  have r : 1 ≤ slack t gs := by
    apply Classical.byContradiction
    intro v
    have i := cross 2 (by omega)
    have j : 4 ≤ uCount t gs h → 2*(3*(outside t gs h).length) ≤ vacancies t gs :=
      fun _ => cross 3 (by omega)
    cases t <;> simp only [if_true,if_false,Bool.false_eq_true] at q <;> omega
  have u : uCount t gs h = 3 := by
    have k := fourImpossible ok fr b s sp
    have i : 4 ≤ uCount t gs h ∧ slack t gs ≤ 1 → 2*(2*(outside t gs h).length) ≤ vacancies t gs :=
      fun _ => cross 2 (by omega)
    have j : 5 ≤ uCount t gs h → 2*(2*(outside t gs h).length) ≤ vacancies t gs :=
      fun _ => cross 2 (by omega)
    have l : 5 ≤ uCount t gs h ∧ slack t gs ≤ 1 → 2*(3*(outside t gs h).length) ≤ vacancies t gs :=
      fun _ => cross 3 (by omega)
    by_cases four : uCount t gs h = 4
    · apply False.elim;apply k four
      cases t <;> simp only [if_true,if_false,Bool.false_eq_true] at q <;> omega
    cases t <;> simp only [if_true,if_false,Bool.false_eq_true] at q <;> omega
  refine ⟨u,r,?_⟩
  intro l
  have i := cross 1 (by omega)
  have c := holeCount ok.1 fr t
  rw [q] at c
  unfold vacancies at i
  unfold edges
  cases t <;> simp only [if_true,if_false,Bool.false_eq_true] at q c ⊢ <;> omega

theorem degreeBill (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs)
    (sub : H ⊆ helpers t gs) :
    let D : Int := (five t gs H).length
    let N : Int := howMany t gs H 3
    let R := total t gs H dark
    let Z := total t gs H weightedU
    let f := total t gs H isFull
    0 ≤ R ∧ R ≤ 2*N ∧ 2*f+R ≤ 2*(fullLabels t gs H).length+2*N ∧
    (R = 2*N → D = 0 → Z % 2 = 0) ∧
    (∀ h ∈ H, rCount t gs h = 0 → 2 ≤ R) ∧
    (0 < R → ∃ h ∈ H, rCount t gs h = 0) := by
  induction H with
  | nil => simp [total,howMany,fullLabels,five]
  | cons h H ih =>
    obtain ⟨i,j⟩ := List.cons_subset.mp sub
    specialize ih j
    have r : rCount t gs h ≤ 3 := (repLimit ok.1 fr i).1
    have d := s.1 _ i
    have n : rCount t gs h = 0 → uCount t gs h = 3 := fun z => (darkBlock ok fr b s i z).1
    have localB : ∀ p ∈ List.range 4, ∀ u ∈ List.range 6, 3 ≤ p+u → p+u ≤ 5 →
        (p = 0 → u = 3) →
        let c : Int := if p+u = 3 then 1 else 0
        0 ≤ dark p u ∧ dark p u ≤ 2*c ∧
        2*isFull p u + dark p u ≤ 2*bonusU p u + 2*c ∧
        (dark p u = 2*c → p+u ≠ 5 → weightedU p u % 2 = 0) ∧
        (p = 0 → 2 ≤ dark p u) ∧ (0 < dark p u → p = 0) := by decide +kernel
    unfold degree at d
    have a := localB _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega)) d.1 d.2 n
    have e : ((fullLabels t gs (h::H)).length : Int) =
        bonusU (rCount t gs h) (uCount t gs h) + (fullLabels t gs H).length := by
      simp only [fullLabels,List.flatMap_cons,List.length_append,fullUse,bonusU,rCount,uCount]
      split <;> simp
    have count (k : Nat) : (howMany t gs (h::H) k : Int) = (howMany t gs H k : Int) +
        (if rCount t gs h + uCount t gs h = k then 1 else 0) := by
      simp [howMany,List.filter_cons,degree];split <;> simp
    have count5 : ((five t gs (h::H)).length : Int) = ((five t gs H).length : Int) +
        (if rCount t gs h + uCount t gs h = 5 then 1 else 0) := count 5
    dsimp only at a ih ⊢
    simp only [e,count5,count,total_cons]
    refine ⟨by omega,by omega,by omega,?_,?_,?_⟩
    · intro eq nd
      have v := a.2.2.2.1 (by omega) (by omega)
      have w := ih.2.2.2.1 (by omega) (by omega)
      rw [Int.add_emod,v,w]; decide
    · intro x mx z
      rcases List.mem_cons.mp mx with rfl|m
      · omega
      have := ih.2.2.2.2.1 _ m z
      omega
    intro k
    by_cases z : rCount t gs h = 0
    · exact ⟨h,List.mem_cons_self,z⟩
    obtain ⟨x,m,n⟩ := ih.2.2.2.2.2 (by omega)
    exact ⟨_,List.mem_cons_of_mem _ m,n⟩
end
end MC.Dense
