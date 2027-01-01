import FoldLine
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}

open Classical
def mode (F : List Gate) (t : Nat) (ρ : Mask → Mask) (x y : Mask) :=
  if shield F t x then y else ρ y
def image (F : List Gate) (t : Nat) (ρ : Mask → Mask) (x : Mask) :=
  mode F t ρ x x

def spare (F : List Gate) (t : Nat) (T : Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (val g = 0 ∨
    (¬shield F t (val g) ∧ (g.1 = T ∨ g.2 = T)) ∨ ¬∃ i ∈ positions, usedAt F i (val g)))

def Images (F : List Gate) (P : Bundle.Plan) (ρ : Mask → Mask) :=
  ∀ x ∈ stage F, ρ x ∈ top P

theorem given (b : Build F P) (w : Images F P ρ) (t : Nat) (y : Mask) (a : x ∈ stage F) :
    Have F P y (mode F t ρ y x) := by
  unfold mode;split
  · exact .base (List.mem_cons_of_mem _ (b.cover a))
  exact .base (w _ a)

theorem Line.fitAll (q : Line F r t T) (c : dot f (nib t T)) (m : x ∈ wires F)
    (n : x ∉ stage F) : Fits F x (image F t (project t T f) x) := by
  unfold image mode;split
  next h =>
    intro i s u
    by_cases z : x = 0
    · simp [z,seeAt]
    obtain rfl := q.separate m n z h s u
    have y := h.1
    have k := q.edge y
    have d : ¬Portals.dark r t t 7 := by rw [k,y];decide
    exact q.profile.clear s d m u n
  exact q.fits c m n


/-- The tag 7 reserves group 7. The tag 8 applies the projection everywhere. -/
structure Policy (F : List Gate) (s t : Nat) (T : Mask) : Prop where
  good : Valid F
  pos : t ∈ positions
  st : T ∈ stage F
  lane : localTo t T
  separate : ∀ {x}, x ∈ wires F → x ∉ stage F → x ≠ 0 → shield F s x →
      ∀ {i}, i ∈ positions → usedAt F i x → i = 7
  fitAll : ∀ {f}, dot f (nib t T) → ∀ {x}, x ∈ wires F → x ∉ stage F →
    Fits F x (image F s (project t T f) x)

theorem Line.policy (q : Line F r t T) : Policy F t t T :=
  ⟨q.good,q.pos,q.st,q.lane,fun {_} m n z h {_} i v => q.separate m n z h i v,fun {_} c {_} m n => q.fitAll c m n⟩

theorem Policy.child (q : Policy F s t T) (b : Build F P) (w : Images F P ρ)
    (m : x ∈ wires F) (nz : x ≠ 0)
    (a : Have F P x (image F s ρ x)) (v : ∀ i ∈ positions, usedAt F i y → usedAt F i x) :
    Have F P y (mode F s ρ y x) := by
  by_cases h : x ∈ stage F
  · exact given b w s y h
  by_cases l : shield F s y
  · have z : shield F s x := ⟨l.1,v _ (by decide) l.2⟩
    simpa only [image,mode,if_pos l,if_pos z] using a.sub v
  by_cases z : shield F s x
  · have d (i) (s : i ∈ positions) (u : usedAt F i y) : False := by
      obtain rfl := q.separate m h nz z s (v _ s u)
      exact l ⟨z.1,u⟩
    exact ⟨fun i s u => (d i s u).elim,fun i s _ _ u _ _ => (d i s u).elim⟩
  simpa only [image,mode,if_neg l,if_neg z] using a.sub v

theorem Policy.next (q : Policy F s t T) (c : dot f (nib t T))
    (b : Build F P) (w : Images F P (project t T f))
    (m : g ∈ F) (n : val g ∉ stage F)
    (l : Have F P g.1 (image F s (project t T f) g.1))
    (h : Have F P g.2 (image F s (project t T f) g.2)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (image F s (project t T f) (val g)) ∧
      Bundle.totalCost Q + (if spare F s T g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have p := q.good
  obtain ⟨a,e⟩ := parents p m
  obtain ⟨nl,nh⟩ := nz p.ok.1 p.fr m
  have u := q.child (y:=val g) b w a nl l fun _ s v => (p.closed _ m _ s v).1
  have v := q.child (y:=val g) b w e nh h fun _ s v => (p.closed _ m _ s v).2
  have eq : image F s (project t T f) (val g) =
      mode F s (project t T f) (val g) g.1 ^^^ mode F s (project t T f) (val g) g.2 := by
    unfold image mode;split
    · rfl
    exact add t T f g.1 g.2
  by_cases o : spare F s T g
  · refine ⟨P,b,stays _,?_,by simp [o]⟩
    rcases (of_decide_eq_true o).2 with d|⟨d,z|z⟩|d
    · have zero : image F s (project t T f) (val g) = 0 := by
        rw [d];unfold image mode project;split <;> simp [nib,dot]
      rw [zero];exact .base List.mem_cons_self
    · have z1 : mode F s (project t T f) (val g) g.1 = 0 := by simp [mode,d,z,project,c]
      simpa [eq,z1] using v
    · have z1 : mode F s (project t T f) (val g) g.2 = 0 := by simp [mode,d,z,project,c]
      simpa [eq,z1] using u
    exact ⟨fun i s y => (d ⟨i,s,y⟩).elim,fun i s _ _ y _ _ => (d ⟨i,s,y⟩).elim⟩
  have j := q.fitAll c (tailVal (List.mem_map_of_mem m)) n
  rw [eq] at j ⊢
  obtain ⟨Q,h1,z,k,w1⟩ := b.step u v j
  exact ⟨Q,h1,z,k,by rw [if_neg o,Nat.add_zero];exact w1⟩

end
end MC.Cut.Strip.Fold
