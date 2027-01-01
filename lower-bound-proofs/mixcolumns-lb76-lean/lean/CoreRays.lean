import CoreSpokes
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5200000
noncomputable section
open Classical
variable {gs : List Gate} {h x y z w v u : Mask}

def Ray (h v x : Mask) := Near (h ^^^ x) 3 ∧ debt h x = v
def ApartAt (x y : Mask) := Near (x ^^^ y) 4 → debt x y ≠ 0

theorem diffRay (a : Ray h v x) (b : Ray h u y) (k : v ≠ u) : ApartAt x y := by
  intro m e
  apply k
  rw [← a.2,← b.2]
  apply compareDebt a.1 b.1 m (by decide) (by decide) (by decide)
  unfold debt at e
  bv_decide

theorem blockRay (a : Near x 4) (b : Near y 4) (k : ApartAt x y) :
    ¬ (x = y ∨ Five.Link true gs x y) :=
  fun p => noPair a b (k ((linked p).le (by decide))) (linked p)

theorem separateRay (a : Near x 4) (b : Near y 4) (d : Near z 4) (k : ApartAt x y)
    (p : x = z ∨ Five.Link true gs x z) (r : y = z ∨ Five.Link true gs y z) : False := by
  have e : (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by bv_decide
  exact noCommon a b d (k (e ▸ (linked p).add (linked r))) p r

theorem twoRays (s : Stage gs) (a : x ∈ absent true gs) (b : y ∈ absent true gs)
    (k : ApartAt x y) : 2 ≤ (absent true gs).length ∧
      2*(absent true gs).length ≤ (gaps gs).length+2 := by
  have o := blockRay (gs:=gs) (atShort s.p x a) (atShort s.p y b) k
  have n : x ≠ y := fun e => o (.inl e)
  refine ⟨subLen (xs:=[x,y]) (by simp [n]) (by simp [a,b]),?_⟩
  have t := cutSize (gs:=gs) (A:=[x]) (B:=[y]) (t:=1) (by simp) (by simp) rfl rfl
    (by intro r i l j;rw [List.mem_singleton.mp i,List.mem_singleton.mp j];exact o)
    (aND s.c.fr) (by simp [a]) (by simp [b]) (by
      intro z m r i l j
      rw [List.mem_singleton.mp i,List.mem_singleton.mp j]
      exact separateRay (atShort s.p _ a) (atShort s.p _ b) (atShort s.p _ m) k)
  simpa [gaps] using t

theorem raySpread {Q : Word} (n : Q.Nodup) (s : ∀ w ∈ Q, Near w 4)
    (a : x ∈ Q) (c : y ∈ Q) (d : z ∈ Q)
    (p : ApartAt x y) (q : ApartAt x z) (r : ApartAt y z) :
    4*Q.length ≤ (holes true gs Q).length + 6 := by
  have nx := s x a
  have ny := s y c
  have nz := s z d
  have ab : ¬ (x = y ∨ Five.Link true gs x y) := blockRay nx ny p
  have ac : ¬ (x = z ∨ Five.Link true gs x z) := blockRay nx nz q
  have bc : ¬ (y = z ∨ Five.Link true gs y z) := blockRay ny nz r
  have xy : x ≠ y := fun t => ab (.inl t)
  have xz : x ≠ z := fun t => ac (.inl t)
  have yz : y ≠ z := fun t => bc (.inl t)
  by_cases k : ∃ w ∈ Q, w ∉ [x,y,z]
  · obtain ⟨w,m,l⟩ := k
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at l
    have nw := s w m
    have cut {u v : Mask} (iu : u ∈ Q) (iv : v ∈ Q) (e : u ≠ v)
        (wu : w ≠ u) (wv : w ≠ v) (a' : ¬ Five.Link true gs u w) (b' : ¬ Five.Link true gs v w) :
        4 + (holes true gs (Q.erase w)).length ≤ (holes true gs Q).length := by
      apply Dense.remove (W:=[u,v]) n m (by simp [e]) (by simp [iu,iv]) (by simp [wu,wv])
      intro b j t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl|rfl
      · exact a' t.sym
      exact b' t.sym
    have v : 4 + (holes true gs (Q.erase w)).length ≤ (holes true gs Q).length := by
      by_cases b : Five.Link true gs x w
      · exact cut c d yz l.2.1 l.2.2 (fun t => separateRay nx ny nw p (.inr b) (.inr t))
          (fun t => separateRay nx nz nw q (.inr b) (.inr t))
      by_cases g : Five.Link true gs y w
      · exact cut a d xz l.1 l.2.2 b (fun t => separateRay ny nz nw r (.inr g) (.inr t))
      exact cut a c xy l.1 l.2.1 b g
    have t := raySpread (n.erase w) (fun _ j => s _ (List.mem_of_mem_erase j))
      ((List.mem_erase_of_ne (Ne.symm l.1)).mpr a) ((List.mem_erase_of_ne (Ne.symm l.2.1)).mpr c)
      ((List.mem_erase_of_ne (Ne.symm l.2.2)).mpr d) p q r
    rw [List.length_erase_of_mem m] at t
    omega
  have b := subLen (ys:=[x,y,z]) n (fun w m => Classical.byContradiction (fun j => k ⟨w,m,j⟩))
  have cut := Dense.remove (t:=true) (gs:=gs) (W:=[y,z]) n a (by simp [yz])
    (by simp [c,d]) (by simp [xy,xz]) (by
      intro w j t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl|rfl
      · exact ab (.inr t)
      exact ac (.inr t))
  have u := (List.mem_erase_of_ne xy.symm).mpr c
  have v := (List.mem_erase_of_ne xz.symm).mpr d
  have cut' := Dense.remove (t:=true) (gs:=gs) (W:=[z]) (n.erase x) u (by simp)
    (by simp [v]) (by simp [yz]) (by
      intro w j t
      rw [List.mem_singleton.mp j] at t
      exact bc (.inr t))
  simp only [List.length_cons,List.length_nil] at b cut cut'
  omega
termination_by Q.length
decreasing_by rw [List.length_erase_of_mem m];have := List.length_pos_of_mem m;omega

theorem threeRays (s : Stage gs) (a : x ∈ absent true gs) (b : y ∈ absent true gs)
    (c : z ∈ absent true gs) (k : ApartAt x y) (l : ApartAt x z) (m : ApartAt y z) :
    3 ≤ (absent true gs).length ∧ 4*(absent true gs).length ≤ (gaps gs).length+6 := by
  have d {x y : Mask} (a : x ∈ absent true gs) (b : y ∈ absent true gs) (k : ApartAt x y) : x ≠ y :=
    fun t => blockRay (gs:=gs) (atShort s.p _ a) (atShort s.p _ b) k (.inl t)
  exact ⟨subLen (xs:=[x,y,z]) (by simp [d a b k,d a c l,d b c m]) (by simp [a,b,c]),
    raySpread (aND s.c.fr) (atShort s.p) a b c k l m⟩

/-- Remove all zero-charge neighbors of the center. Each of them misses
all three charged spokes. Apply the three-point bound on what remains. -/
theorem rayExtras {Q W : Word} (n : Q.Nodup) (s : ∀ r ∈ Q, Near r 4)
    (a : x ∈ Q) (b : y ∈ Q) (c : z ∈ Q) (k : ApartAt x y)
    (l : ApartAt x z) (m : ApartAt y z) (nd : W.Nodup) (sub : W ⊆ Q)
    (off : ∀ w ∈ W, ApartAt w x ∧ ApartAt w y ∧ ApartAt w z) :
    4*Q.length + 2*W.length ≤ (holes true gs Q).length + 6 := by
  induction W generalizing Q with
  | nil => simpa using raySpread (gs:=gs) n s a b c k l m
  | cons w W ih =>
    obtain ⟨e,v⟩ := List.cons_subset.mp sub
    obtain ⟨t,r⟩ := List.nodup_cons.mp nd
    obtain ⟨i,j,u⟩ := off w List.mem_cons_self
    have d {x y : Mask} (a : x ∈ Q) (b : y ∈ Q) (k : ApartAt x y) : x ≠ y :=
      fun p => blockRay (gs:=gs) (s _ a) (s _ b) k (.inl p)
    have p := Dense.remove (gs:=gs) (t:=true) (W:=[x,y,z]) n e
      (by simp [d a b k,d a c l,d b c m]) (by simp [a,b,c])
      (by simp [d e a i,d e b j,d e c u]) (by
        intro v mv f
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mv
        have h : ApartAt w v := by rcases mv with rfl|rfl|rfl <;> assumption
        exact blockRay (s _ e) (s _ (by rcases mv with rfl|rfl|rfl <;> assumption)) h (.inr f))
    have h := ih (n.erase w) (fun _ i => s _ (List.mem_of_mem_erase i))
      ((List.mem_erase_of_ne (d e a i).symm).mpr a) ((List.mem_erase_of_ne (d e b j).symm).mpr b)
      ((List.mem_erase_of_ne (d e c u).symm).mpr c) r
      (fun x f => (List.mem_erase_of_ne (show x ≠ w from fun h => t (h ▸ f))).mpr (v f))
      (fun _ f => off _ (List.mem_cons_of_mem _ f))
    rw [List.length_erase_of_mem e] at h
    simp only [List.length_cons,List.length_nil] at p ⊢
    omega
end
#print axioms MC.Island.rayExtras
end MC.Island
