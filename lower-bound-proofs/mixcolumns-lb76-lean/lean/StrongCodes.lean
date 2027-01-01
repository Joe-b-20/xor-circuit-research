import CoverEight
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Reverse
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

def strongSeries (L : List Code) := goal.filter fun t =>
  L.any fun x => (hits x).contains t || L.any fun y => x ^^^ y == t


theorem strongHitSeries {x t : Code} {L : List Code} (e : x ∈ L) (n : x ≠ 0) (u : t ∈ goal)
    (q : available (x ^^^ t)) : t ∈ strongSeries L := by
  have d : t ∈ hits x := List.mem_filter.mpr ⟨u,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr n,q⟩⟩
  exact List.mem_filter.mpr ⟨u,List.any_eq_true.mpr ⟨x,e,
    Bool.or_eq_true_iff.mpr (.inl (List.contains_iff_mem.mpr d))⟩⟩

theorem strongPairSeries {x y : Code} {L : List Code} (e : x ∈ L) (f : y ∈ L)
    (u : x ^^^ y ∈ goal) : x ^^^ y ∈ strongSeries L :=
  List.mem_filter.mpr ⟨u,List.any_eq_true.mpr ⟨x,e,
    Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨y,f,beq_iff_eq.mpr rfl⟩))⟩⟩

private theorem monotone {L M : List Code} (s : L ⊆ M) : strongSeries L ⊆ strongSeries M := by
  intro t m
  obtain ⟨u,m⟩ := List.mem_filter.mp m
  obtain ⟨x,e,d⟩ := List.any_eq_true.mp m
  refine List.mem_filter.mpr ⟨u,List.any_eq_true.mpr ⟨x,s e,Bool.or_eq_true_iff.mpr ?_⟩⟩
  rcases Bool.or_eq_true_iff.mp d with d|d
  · exact .inl d
  obtain ⟨y,f,k⟩ := List.any_eq_true.mp d
  exact .inr (List.any_eq_true.mpr ⟨y,s f,k⟩)

private theorem strongND (L : List Code) : (strongSeries L).Nodup :=
  (show goal.Nodup by native_decide).filter _

private theorem sparse {x y z : Code} {L : List Code} (s : L ⊆ [x,y,z])
    (a : x ^^^ z ∉ goal) (b : y ^^^ z ∉ goal) : (strongSeries L).length ≤ 6 := by
  have sub : strongSeries L ⊆ hits x ++ hits y ++ hits z ++ pair x y := by
    intro t m
    obtain ⟨u,m⟩ := List.mem_filter.mp m
    obtain ⟨w,e,d⟩ := List.any_eq_true.mp m
    have c := s e
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at c ⊢
    rcases Bool.or_eq_true_iff.mp d with k|k
    · have m := List.contains_iff_mem.mp k
      rcases c with rfl|rfl|rfl <;> grind only
    obtain ⟨v,f,p⟩ := List.any_eq_true.mp k
    have h := s f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have q := beq_iff_eq.mp p
    subst t
    have ne : w ≠ v := by
      intro e;rw [e,show v ^^^ v = 0 by bv_decide] at u
      exact (show (0 : Code) ∉ goal by native_decide) u
    have u' : v ^^^ w ∈ goal := by rw [show v ^^^ w = w ^^^ v by bv_decide];exact u
    have t₁ := pairMem w v u
    have t₂ : w ^^^ v ∈ pair v w := by rw [show w ^^^ v = v ^^^ w by bv_decide];exact pairMem _ _ u'
    right
    rcases c with rfl|rfl|rfl <;> rcases h with h|h|h <;> grind only
  have h := subLen (strongND L) sub
  simp only [List.length_append] at h
  have := two x
  have := two y
  have := two z
  have := pairSize x y
  omega

private theorem denseSmall {x y z : Code} {L : List Code} (s : L ⊆ [x,y,z])
    (a : x ^^^ y ∈ goal) (b : x ^^^ z ∈ goal)
    (h : (hits x).length + (hits y).length + (hits z).length ≤ 4) : (strongSeries L).length ≤ 6 := by
  have nk : y ^^^ z ∉ goal := by
    have t := (show ∀ u ∈ goal, ∀ v ∈ goal, u ^^^ v ∉ goal by native_decide) _ a _ b
    rwa [show x ^^^ y ^^^ (x ^^^ z) = y ^^^ z by bv_decide] at t
  have sub : strongSeries L ⊆ hits x ++ hits y ++ hits z ++ [x ^^^ y] ++ [x ^^^ z] := by
    intro t m
    obtain ⟨u,m⟩ := List.mem_filter.mp m
    obtain ⟨w,e,d⟩ := List.any_eq_true.mp m
    have c := s e
    simp only [List.mem_cons,List.not_mem_nil,or_false,List.mem_append] at c ⊢
    rcases Bool.or_eq_true_iff.mp d with k|k
    · have m := List.contains_iff_mem.mp k
      rcases c with rfl|rfl|rfl <;> grind only
    obtain ⟨v,f,p⟩ := List.any_eq_true.mp k
    have h := s f
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    have q := beq_iff_eq.mp p
    subst t
    have ne : w ≠ v := by
      intro e;rw [e,show v ^^^ v = 0 by bv_decide] at u
      exact (show (0 : Code) ∉ goal by native_decide) u
    have u' : v ^^^ w ∈ goal := by rw [show v ^^^ w = w ^^^ v by bv_decide];exact u
    have ws : w ^^^ v = v ^^^ w := by bv_decide
    rcases c with rfl|rfl|rfl <;> rcases h with h|h|h <;> grind only
  have j := subLen (strongND L) sub
  simp only [List.length_append,List.length_cons,List.length_nil] at j
  omega

private theorem triTable : ∀ x : Code, (hits x).length = 1 →
    ∀ a ∈ goal, (hits (x ^^^ a)).length = 2 → ∀ b ∈ goal,
    (strongSeries [x,x ^^^ a,x ^^^ b]).length ≤ 6 := by native_decide

private theorem dense {x y z : Code} {L : List Code} (s : L ⊆ [x,y,z])
    (a : x ^^^ y ∈ goal) (b : x ^^^ z ∈ goal) : (strongSeries L).length ≤ 6 := by
  by_cases k : (hits x).length + (hits y).length + (hits z).length ≤ 4
  · exact denseSmall s a b k
  have := two x
  have := two y
  have := two z
  have u := apart x _ a
  have v := apart x _ b
  have e : x ^^^ (x ^^^ y) = y := by bv_decide
  have f : x ^^^ (x ^^^ z) = z := by bv_decide
  rw [e] at u
  rw [f] at v
  have n := triTable x (by omega) _ a (by rw [e];omega) _ b
  rw [e,f] at n
  exact Nat.le_trans (subLen (strongND L) (monotone s)) n

private theorem small (L : List Code) (l : L.length ≤ 2) :
    (strongSeries L).length ≤ 2*L.length := by
  have sub : strongSeries L ⊆ series L := by
    intro t m
    obtain ⟨u,m⟩ := List.mem_filter.mp m
    obtain ⟨w,e,d⟩ := List.any_eq_true.mp m
    rcases Bool.or_eq_true_iff.mp d with k|k
    · have h := Bool.and_eq_true_iff.mp (List.mem_filter.mp (List.contains_iff_mem.mp k)).2
      exact hitSeries e (bne_iff_ne.mp h.1) u h.2
    obtain ⟨v,f,p⟩ := List.any_eq_true.mp k
    rw [←beq_iff_eq.mp p] at u ⊢
    exact pairSeries e f u
  have h := subLen (strongND L) sub
  match L with
  | [] => simpa [series] using h
  | [x] =>
    have := two x
    rw [series] at h
    change _ ≤ 2;omega
  | [x,y] =>
    have := two x;have := two y;have := pairSize x y
    simp only [series,List.length_append] at h
    change _ ≤ 4;omega
  | _::_::_::_ => simp at l

theorem strongBound (L : List Code) (u : L.length ≤ 3) : (strongSeries L).length ≤ 2*L.length := by
  by_cases s : L.length ≤ 2
  · exact small L s
  match L with
  | [] | [_] | [_,_] => simp at s
  | [a,b,c] =>
    change _ ≤ 6
    have swap (v w : Code) : v ^^^ w ∈ goal ↔ w ^^^ v ∈ goal := by
      rw [show v ^^^ w = w ^^^ v by bv_decide]
    have ord {p q r : Code} (h : (a = p ∨ a = q ∨ a = r) ∧
        (b = p ∨ b = q ∨ b = r) ∧ (c = p ∨ c = q ∨ c = r)) : [a,b,c] ⊆ [p,q,r] := by
      intro x m
      simp at m ⊢; rcases m with rfl|rfl|rfl
      · exact h.1
      · exact h.2.1
      exact h.2.2
    by_cases xy : a ^^^ b ∈ goal
    · by_cases xz : a ^^^ c ∈ goal
      · exact dense (List.Subset.refl _) xy xz
      by_cases yz : b ^^^ c ∈ goal
      · exact dense (ord (by simp)) ((swap _ _).mp xy) yz
      exact sparse (List.Subset.refl _) xz yz
    by_cases xz : a ^^^ c ∈ goal
    · by_cases yz : b ^^^ c ∈ goal
      · exact dense (ord (by simp)) ((swap _ _).mp xz) ((swap _ _).mp yz)
      exact sparse (ord (p:=a) (q:=c) (r:=b) (by simp)) xy (fun m => yz ((swap _ _).mp m))
    exact sparse (ord (p:=b) (q:=c) (r:=a) (by simp))
      (fun m => xy ((swap _ _).mp m)) (fun m => xz ((swap _ _).mp m))
  | _::_::_::_::_ => simp at u

end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
