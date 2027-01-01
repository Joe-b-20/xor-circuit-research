import PortalsSpace
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}

def view (i t : Nat) := Lens.window i &&& stripe t == stripe t
theorem viewLaw (m : i ∈ positions) (n : t ∈ positions) (b : localTo t x) :
    seeAt i x = if view i t then x else 0 := by
  have k : ∀ j ∈ positions, ∀ a ∈ positions, Lens.window j &&& stripe a = stripe a ∨
      Lens.window j &&& stripe a = 0 := by native_decide
  unfold localTo at b
  unfold seeAt view;split
  next y => have := beq_iff_eq.mp y;bv_decide
  next y => have := (k i m t n).resolve_left (fun e => y (beq_iff_eq.mpr e));bv_decide

def shown (i s t : Nat) := view i s && view i t
def hiddenAt (i s t : Nat) := !view i s && !view i t

structure Fault (F : List Gate) (s t : Nat) (D : Mask → Prop) : Prop where
  left : s ∈ positions
  right : t ∈ positions
  sub : Space D
  erase : ∀ {i x}, i ∈ positions → D x → x ≠ 0 → seeAt i x = 0 → hiddenAt i s t
  full : ∀ {i x}, i ∈ positions → D x → x ≠ 0 → seeAt i x = x → shown i s t
  off : ∀ {i x}, i ∈ positions → D x → hiddenAt i s t → seeAt i x = 0
  on : ∀ {i x}, i ∈ positions → D x → shown i s t → seeAt i x = x
  cheap : (s = t ∧ ∀ x, D x → x ≠ 0 → x ∈ stage F) ∨
    (s ≠ t ∧ ∃ g : Gate, g.1 ∈ stage F ∧ g.2 ∈ stage F ∧ ∀ x, D x → x ≠ 0 → x = val g)

theorem monoFault (m : t ∈ positions) (d : Space D)
    (l : ∀ x, D x → localTo t x) (c : ∀ x, D x → x ≠ 0 → x ∈ stage F) :
    Fault F t t D := by
  refine ⟨m,m,d,?_,?_,?_,?_,.inl ⟨rfl,c⟩⟩
  · intro i x v z n h
    rw [viewLaw v m (l x z)] at h
    by_cases a : view i t <;> simp [hiddenAt,a] at h ⊢; exact n h
  · intro i x v z n h
    rw [viewLaw v m (l x z)] at h
    by_cases a : view i t <;> simp [shown,a] at h ⊢;exact n h.symm
  · intro i x v z h
    rw [viewLaw v m (l x z)]
    simp [hiddenAt] at h;rw [h];rfl
  intro i x v z h
  rw [viewLaw v m (l x z),if_pos (Bool.and_eq_true_iff.mp h).1]

theorem oneStage (p : Valid F) (m : x ∈ stage F) (n : x ≠ 0) :
    ∃ t, Fault F t t (EitherZero x) := by
  obtain ⟨i,s,k⟩ := laneStage p m n
  refine ⟨i,monoFault s ⟨.inl rfl,fun h k => xorClosed h k⟩ ?_ ?_⟩
  · rintro _ (rfl|rfl)
    · simp [localTo]
    exact k
  exact fun _ h v => (Or.resolve_left h v).symm ▸ m

theorem twoStage (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (l : g.1 ∈ stage F) (u : g.2 ∈ stage F) :
    ∃ s t, Fault F s t (EitherZero (val g)) := by
  obtain ⟨z1,z2⟩ := nz p.ok.1 p.fr m
  obtain ⟨s,a,v⟩ := laneStage p l z1
  obtain ⟨t,b,w⟩ := laneStage p u z2
  have d : s ≠ t := by
    intro e;subst t
    apply n;apply keepAll m l u _ p.ok.1 p.fr
    apply laneOf a;unfold localTo at v w;unfold val;bv_decide
  refine ⟨s,t,a,b,⟨.inl rfl,fun h k => xorClosed h k⟩,?_,?_,?_,?_,.inr ⟨d,g,l,u,
    fun _ h k => Or.resolve_left h k⟩⟩
  case refine_3 =>
    intro i x e y k
    rcases y with rfl|rfl
    · simp [seeAt]
    have eq : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
    simp [hiddenAt] at k
    simp [eq,viewLaw e a v,viewLaw e b w,k.1,k.2]
  case refine_4 =>
    intro i x e y k
    rcases y with rfl|rfl
    · simp [seeAt]
    have eq : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
    rw [eq,viewLaw e a v,viewLaw e b w,if_pos (Bool.and_eq_true_iff.mp k).1,if_pos (Bool.and_eq_true_iff.mp k).2];rfl
  all_goals
    intro i x e y k o
    obtain rfl := Or.resolve_left y k
    have eq : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
    rw [eq,viewLaw e a v,viewLaw e b w] at o
    unfold val at k
    cases h : view i s <;> cases f : view i t <;>
      simp only [shown,hiddenAt,h,f,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        ↓reduceIte,Bool.true_and,Bool.false_and,val] at o ⊢ <;> bv_decide

theorem planeFault (p : Valid F) {z : Mask}
    (a : x ∈ stage F) (b : y ∈ stage F) (c : z ∈ stage F)
    (x1 : x ≠ 0) (y1 : y ≠ 0) (z1 : z ≠ 0) (e : x ^^^ y ^^^ z = 0) :
    ∃ t, Fault F t t (plane x y) := by
  obtain ⟨i,u,w⟩ := laneStage p a x1
  obtain ⟨j,v,h⟩ := laneStage p b y1
  obtain ⟨k,s,d⟩ := laneStage p c z1
  obtain rfl := sameLane u w x1 v h y1 s d e
  refine ⟨i,monoFault u (planeSpace x y) ?_ ?_⟩
  · intro t f;unfold plane at f;unfold localTo at w h ⊢;bv_decide
  intro t f g
  rcases Or.resolve_left f g with rfl|rfl|rfl
  · exact a
  · exact b
  rwa [show x ^^^ y = z from by bv_decide]

end
end MC.Cut.Strip.Portals
