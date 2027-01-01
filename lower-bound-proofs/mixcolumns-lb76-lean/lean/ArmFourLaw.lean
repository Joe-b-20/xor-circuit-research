import ArmFourTest
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 3000000
set_option maxRecDepth 6200
variable {F T : List Gate} {t : Bool} {U V Z : Word} {i : Nat}
variable {h k r y z x : Mask}

theorem member (p : Duality t F T U) (a : Rich t F h) :
    (h,bucket t h) ∈ roster t := by
  rw [roster_eq]
  exact (fullSpec ((repLimit p.ok.1 p.fr a.1).2 a.2)).1

theorem locatedAt (p : Duality t F T U) (a : Rich t F h) (w : site t h = i) :
    (h,bucket t h) ∈ choicesAt t i := by
  apply List.mem_filter.mpr
  refine ⟨member p a,beq_iff_eq.mpr ?_⟩
  rw [index_eq];exact w

theorem armCap (p : Duality t F T U) (a : Rich t F h)
    (d : Z.Nodup) (s : Z ⊆ U) : clearArms t (bucket t h) Z := by
  obtain ⟨A,B,C,m,u,v,w⟩ := three p a
  have nd := m.nodup_iff.mp (packetND t _ (member p a))
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have one (l b c : Word) (ne : l ≠ b) (nj : l ≠ c)
      (i : b ∈ bucket t h) (j : c ∈ bucket t h) (e : mass (!t) T (test3 t l b c) = 2) :
      (Z.filter (singleAt t (bucket t h) l)).length ≤ 2 := by
    rw [p.bill] at e
    rw [← e]
    apply subLen (d.filter _)
    intro x mx
    obtain ⟨x1,x2⟩ := List.mem_filter.mp mx
    have mb := List.all_eq_true.mp x2 b i
    have mc := List.all_eq_true.mp x2 c j
    exact List.mem_filter.mpr ⟨s x1,Bool.and_eq_true_iff.mpr
      ⟨(Bool.or_eq_true_iff.mp mb).resolve_left (fun a => ne (beq_iff_eq.mp a)),
       (Bool.or_eq_true_iff.mp mc).resolve_left (fun a => nj (beq_iff_eq.mp a))⟩⟩
  have ia : A ∈ bucket t h := m.mem_iff.mpr (by simp)
  have ib : B ∈ bucket t h := m.mem_iff.mpr (by simp)
  have ic : C ∈ bucket t h := m.mem_iff.mpr (by simp)
  apply List.all_eq_true.mpr
  intro l ml
  apply decide_eq_true
  have n := m.mem_iff.mp ml
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl
  · exact one _ _ _ nd.1.1 nd.1.2 ib ic u
  · exact one _ _ _ nd.2.1 (Ne.symm nd.1.1) ic ia v
  · exact one _ _ _ (Ne.symm nd.1.2) (Ne.symm nd.2.1) ia ib w

theorem distinct (s : Twins t F h k) (v : site t r = nextSite t (site t h)) :
    h ≠ r ∧ k ≠ r := by
  have a : site t r ≠ site t h := by rw [v];exact diff t _
  exact ⟨fun e => a (congrArg (site t) e.symm),
         fun e => a ((congrArg (site t) e.symm).trans s.same.symm)⟩

theorem freeTag (p : Duality t F T U) (s : Twins t F h k) (a : Rich t F r)
    (v : site t r = nextSite t (site t h)) (i : x ∈ U) :
    spare t (duo t h k) (r,bucket t r) x := by
  have ne := distinct s v
  unfold spare
  rw [s.off p i,Bool.false_or,Bool.not_eq_true']
  apply Bool.eq_false_iff.mpr
  intro j
  obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp j
  rcases Bool.or_eq_true_iff.mp u with g|g
  · exact ne.1 (Dual.unique p s.left a i g w)
  · exact ne.2 (Dual.unique p s.right a i g w)

theorem sharedTag (p : Duality t F T U) (q : Duality (!t) T F V)
    (s : Twins t F h k) (a : Rich t F r) (v : site t r = nextSite t (site t h)) :
    (core t).filter (shared (duo t h k) (r,bucket t r)) ⊆ V := by
  intro x mx
  obtain ⟨b,c⟩ := List.mem_filter.mp mx
  have ne := distinct s v
  have n : 2 ≤ degreeAt F x := by
    rcases Bool.or_eq_true_iff.mp c with m|m
    · obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp m
      exact twice p s.left s.right s.ne i j
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp m
    rcases Bool.or_eq_true_iff.mp i with d|d
    · exact twice p s.left a ne.1 d j
    · exact twice p s.right a ne.2 d j
  apply List.count_pos_iff.mp
  rw [q.count,Bool.not_not,weight,if_pos b]
  omega

theorem tripleBill (p : Duality t F T U) (s : Twins t F h k) (a : Rich t F r)
    (v : site t r = nextSite t (site t h))
    (m : (core t).any (tripleHit (duo t h k) (r,bucket t r))) : 1 ≤ overflowAt t F := by
  obtain ⟨x,b,u⟩ := List.any_eq_true.mp m
  obtain ⟨c,w⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp c
  have ne := distinct s v
  have pay (l : Mask) (g : Rich t F l) (y : (bucket t l).flatten.contains x) :
      l ∈ (rich t F).filter (fun f => (bucket t f).flatten.contains x) :=
    List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨g.1,beq_iff_eq.mpr g.2⟩,y⟩
  have l : 3 ≤ need t (rich t F) x := by
    apply subLen (xs:=[h,k,r]) (by simp [s.ne,ne.1,ne.2])
    intro o mo
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mo
    rcases mo with rfl|rfl|rfl
    · exact pay _ s.left i
    · exact pay _ s.right j
    · exact pay _ a w
  have e := bound p x
  have g := subCost (A:=[x]) (B:=core t) (by simp) (by simp [b]) (spill F)
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at g
  change degreeAt F x - 2 ≤ overflowAt t F at g
  omega
#print axioms MC.Demand.armCap
end MC.Demand
