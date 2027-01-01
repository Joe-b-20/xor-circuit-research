import DarkBlocks
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 5500000
noncomputable section
variable {t : Bool} {gs : List Gate}

theorem numbers {t : Bool} {y P D N Z R f a A K r : Int}
    (evenR : R % 2 = 0)
    (p : 0 ≤ y ∧ y ≤ (if t then 1 else 2) ∧ 0 ≤ D ∧ 0 ≤ N ∧
      P ≤ (if t then 36 else 48) ∧ f ≤ 7 ∧ a ≤ (if t then 3 else 2) ∧
      f+2*a ≤ (if t then 14 else 10) ∧ 0 ≤ K)
    (q : 0 ≤ R ∧ R ≤ 2*N ∧ 2*f+R ≤ 2*A+2*N ∧
      (R = 2*N → D = 0 → Z % 2 = 0) ∧
      (0 < R → 1 ≤ r ∧ (r = 1 → P+2 ≤ (if t then 36 else 48))))
    (c : r = y+R+K-(if t then 4 else 8) ∧ 0 ≤ r ∧
      2*r+2*D+((if t then 36 else 48)-P) ≤ 2*(f+a-(if t then 8 else 6)) ∧
      N+2*y ≤ (if t then 3 else 2)+D ∧ Z ≤ 2*A+a ∧
      K ≤ (if t then 1 else 2)*((if t then 7 else 8)-A) ∧
      2*((if t then 8 else 6)+2*(if t then 7 else 8)+y+R)+2*D+
        ((if t then 36 else 48)-P) ≤ 2*(Z+f+(if t then 4 else 8))) :
    t = false ∧ R = 0 ∧ y = 0 ∧ K = 8 ∧ A = 4 := by
  have splitY : y = 0 ∨ y = 1 ∨ y = 2 := by split at p <;> omega
  have splitR : R = 0 ∨ 2 ≤ R := by omega
  cases t <;> simp only [if_true,if_false,Bool.false_eq_true] at *
  · have low : 20 + 6*y + 3*R + (48-P) ≤ 6*A := by omega
    have lim : y+r ≤ 1 := by omega
    have zr : R = 0 := by omega
    have hi : 4+y ≤ A := by omega
    refine ⟨True.intro,zr,by omega,by omega,by omega⟩
  rcases splitR with h|h <;> rcases splitY with h'|h'|h' <;> omega

theorem parityD (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs)
    {H : Word} (sub : H ⊆ helpers t gs) : total t gs H dark % 2 = 0 := by
  induction H with
  | nil => rfl
  | cons h H ih =>
    obtain ⟨m,i⟩ := List.cons_subset.mp sub
    rw [total_cons,Int.add_emod,ih i,dark]
    split
    · rename_i p;rw [(darkBlock ok fr b s m p).1];decide
    decide

theorem last (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs) :
    t = false ∧ (∀ h ∈ helpers t gs, rCount t gs h ≠ 0) ∧
      Y gs = 0 ∧ (bills t gs).length = 8 ∧ busy t gs = 4 := by
  have c := cost ok fr b s
  have u := degreeBill ok fr b s (List.Subset.refl _)
  change 0 ≤ stat t gs dark ∧ stat t gs dark ≤ 2*(small t gs : Int) ∧
    2*stat t gs isFull + stat t gs dark ≤ 2*(fullLabels t gs (helpers t gs)).length+2*(small t gs : Int) ∧
    (stat t gs dark = 2*(small t gs : Int) → (big t gs : Int) = 0 → stat t gs weightedU % 2 = 0) ∧
    (∀ h ∈ helpers t gs, rCount t gs h = 0 → 2 ≤ stat t gs dark) ∧
    (0 < stat t gs dark → ∃ h ∈ helpers t gs, rCount t gs h = 0) at u
  have g : (fullLabels t gs (helpers t gs)).length ≤ busy t gs := fullEngaged ok.1 fr _
  have darkBound (z : 0 < stat t gs dark) : 1 ≤ slack t gs ∧
      (slack t gs = 1 → (edges t gs : Int)+2 ≤ (if t then 36 else 48)) := by
    obtain ⟨h,m,k⟩ := u.2.2.2.2.2 z
    exact (darkBlock ok fr b s m k).2
  have n := numbers (t:=t) (y:=Y gs) (P:=edges t gs) (D:=big t gs) (N:=small t gs)
    (Z:=stat t gs weightedU) (R:=stat t gs dark) (f:=stat t gs isFull) (a:=(loaded t gs).length)
    (A:=busy t gs) (K:=(bills t gs).length) (r:=slack t gs)
    (parityD ok fr b s (List.Subset.refl _))
    (by simp only [Strict,limitF,limitS] at s
        exact ⟨b.2.2.2.1,b.2.2.2.2.1,by omega,by omega,s.2.2.2.2.2.2.2.1,
          s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,by omega⟩)
    ⟨u.1,u.2.1,by omega,u.2.2.2.1,darkBound⟩
    (by
      have v := b.2.1
      have i := b.2.2.1
      refine ⟨?_,c.1,c.2.1,c.2.2.2.1,c.2.2.2.2.1,?_,?_⟩
      · cases t <;> simp [slack,needBits,i]
      · have j := c.2.2.2.2.2.1
        cases t <;> simp only [wide,if_true,if_false,Bool.false_eq_true] at j v ⊢ <;> omega
      have j := c.2.2.2.2.2.2
      cases t <;> simp only [needBits,if_true,if_false,Bool.false_eq_true] at j v ⊢ <;> omega)
  refine ⟨n.1,?_,n.2.2.1,by omega,by omega⟩
  intro h m z
  have := u.2.2.2.2.1 h m z
  omega
end
#print axioms MC.Dense.last
end MC.Dense
