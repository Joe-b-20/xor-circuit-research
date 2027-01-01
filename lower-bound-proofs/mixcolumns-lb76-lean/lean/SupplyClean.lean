import SupplyThirteen
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 7000000
set_option maxRecDepth 13000
variable {G F : List Gate} {I J : Word} {x y z : Mask}

variable {i : Nat}
def ray (i : Nat) (z x : Mask) := x ^^^ if even (nib i x) then 0 else z

theorem rayAdd (i : Nat) (z x y : Mask) : ray i z (x ^^^ y) = ray i z x ^^^ ray i z y := by
  simp only [ray,nibXor,even];bv_decide

def alive (i : Nat) (z : Mask) (g : Gate) := ray i z g.1 != 0 && ray i z g.2 != 0

theorem rayRun (i : Nat) (w : containsAll I G) (z : Mask) :
    ∃ H : List Gate, containsAll (I.map (ray i z)) H ∧ H.length = (G.filter (alive i z)).length ∧
      ∀ x ∈ G.map val ++ I, ray i z x ∈ H.map val ++ I.map (ray i z) := by
  induction G with
  | nil => exact ⟨[],True.intro,rfl,fun _ m => List.mem_map_of_mem m⟩
  | cons g G ih =>
    obtain ⟨H,c,n,q⟩ := ih w.2.2
    have a := q _ w.1
    have b := q _ w.2.1
    have e : ray i z (val g) = ray i z g.1 ^^^ ray i z g.2 := rayAdd _ _ _ _
    rw [List.filter_cons];split
    · refine ⟨(ray i z g.1,ray i z g.2)::H,⟨a,b,c⟩,by simp [n],?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|l
      · rw [e];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (q _ l)
    next h =>
      refine ⟨H,c,n,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|l
      · rw [e]
        by_cases t : ray i z g.1 = 0
        · simpa [t] using b
        have l : ray i z g.2 = 0 := Classical.byContradiction fun d =>
          h (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr t,bne_iff_ne.mpr d⟩)
        simpa [l] using a
      exact q _ l

theorem raySource (p : basic I) (v : i = 2 ∨ i = 7) (e : localTo i z) :
    basic (I.map (ray i z)) := by
  have fact (x) (m : x ∈ I) :
      ray i z x = x ∨ localTo i (ray i z x) ∧ localTo i x := by
    have a := p.1 x m i (by rcases v with rfl|rfl <;> decide)
    rcases v with rfl|rfl <;> simp only [ray,localTo,stripe,nib,even] at a e ⊢ <;> bv_decide
  constructor
  · intro y h
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
    rcases fact _ m with d|d
    · rw [d];exact p.1 _ m
    suffices ∀ u, localTo i u → Pure u from this _ d.1
    intro u l j a b
    have c : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
      simpa [positions,List.range_succ] using a
    rcases v with rfl|rfl <;> rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [localTo,stripe,nib] at l b ⊢ <;> bv_decide
  intro j a x m b
  obtain ⟨t,r,rfl⟩ := List.mem_map.mp m
  rcases fact _ r with d|d
  · rw [d] at b ⊢;exact p.2 j a t r b
  have k : ∀ u, localTo i u → ∀ j ∈ [3,11,19,27], u.getLsbD j → False := by
    intro u l j h q
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases v with rfl|rfl <;> rcases h with rfl|rfl|rfl|rfl <;> unfold localTo stripe at l <;> bv_decide
  exact (k _ d.1 j a b).elim

theorem pure13 (w : containsAll I G) (out : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (n : G.length ≤ 13) : containsAll (I.filter clearAt) G := by
  have use (i : Nat) (v : i = 2 ∨ i = 7) (z : Mask) (m : z ∈ I)
      (g : Gate) (mg : g ∈ G) (e : z = g.1 ∨ z = g.2) : even (nib i z) := by
    apply Classical.byContradiction
    intro odd
    have l := p.1 _ m i (by rcases v with rfl|rfl <;> decide)
      (by intro u;rw [u] at odd;exact odd (by decide))
    have c := raySource p v l
    obtain ⟨H,a,b,t⟩ := rayRun i w z
    have u : primary (col 3) ⊆ H.map val ++ I.map (ray i z) := by
      intro x d
      have q := t x (out d)
      have s := Bool.and_eq_true_iff.mp (List.all_eq_true.mp needed.1 _ d)
      have j : even (nib i x) := by rcases v with rfl|rfl;exact s.2;exact s.1
      rw [ray,if_pos j,show x ^^^ (0:Mask) = x by bv_decide] at q;exact q
    have d := thirteen a u c
    have all : G.filter (alive i z) = G :=
      List.Sublist.eq_of_length List.filter_sublist (Nat.le_antisymm (List.length_filter_le _ _) (by omega))
    have t := Bool.and_eq_true_iff.mp (List.mem_filter.mp (show g ∈ G.filter (alive i z) by rw [all];exact mg)).2
    have zero : ray i z z = 0 := by rw [ray,if_neg odd];bv_decide
    rcases e with e|e
    · exact bne_iff_ne.mp t.1 (e ▸ zero)
    exact bne_iff_ne.mp t.2 (e ▸ zero)
  have ops (g : Gate) (v : g ∈ G) (x) (t : x ∈ I) (u : x = g.1 ∨ x = g.2) :
      x ∈ I.filter clearAt := List.mem_filter.mpr ⟨t,Bool.and_eq_true_iff.mpr
        ⟨use 7 (.inr rfl) x t g v u,use 2 (.inl rfl) x t g v u⟩⟩
  suffices ∀ F : List Gate, F ⊆ G → containsAll I F → containsAll (I.filter clearAt) F from
    this _ (List.Subset.refl _) w
  intro F
  induction F with
  | nil => exact fun _ _ => True.intro
  | cons g F ih =>
    intro s k
    obtain ⟨a,b⟩ := List.cons_subset.mp s
    exact ⟨List.mem_append.mpr ((List.mem_append.mp k.1).imp_right fun m => ops g a _ m (.inl rfl)),
      List.mem_append.mpr ((List.mem_append.mp k.2.1).imp_right fun m => ops g a _ m (.inr rfl)),ih b k.2.2⟩
#print axioms pure13
end MC.Cut.Strip.Supply
