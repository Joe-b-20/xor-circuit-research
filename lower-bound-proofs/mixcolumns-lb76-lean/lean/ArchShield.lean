import ArchIsolate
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
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge

/-- Keep the nonstage program of a whole isolated block unchanged. -/
def shield (F : List Gate) (s : Nat) (x : Mask) :=
  ∃ i ∈ positions, block i = s ∧ usedAt F i x

def mode (F : List Gate) (t : Nat) (ρ : Mask → Mask) (x y : Mask) :=
  if shield F t x then y else ρ y
def image (F : List Gate) (t : Nat) (ρ : Mask → Mask) (x : Mask) :=
  mode F t ρ x x

def spare (F : List Gate) (t : Nat) (T : Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (val g = 0 ∨
    (¬shield F t (val g) ∧ (g.1 = T ∨ g.2 = T)) ∨ ¬∃ i ∈ positions, usedAt F i (val g)))

theorem given (b : Build F P) (w : Images F P ρ) (t : Nat) (y : Mask) (a : x ∈ stage F) :
    Have F P y (mode F t ρ y x) := by
  unfold mode;split
  · exact .base (List.mem_cons_of_mem _ (b.cover a))
  exact .base (w _ a)


structure Protected (F : List Gate) (s t : Nat) (T : Mask) : Prop extends Global F t T where
  separate : ∀ {x}, x ∈ wires F → x ∉ stage F → shield F s x →
    ∀ {i}, i ∈ positions → usedAt F i x → block i = s
  clear : ∀ {x}, x ∈ wires F → x ∉ stage F →
    ∀ {i}, i ∈ positions → block i = s → usedAt F i x → seeAt i x = x

theorem Protected.fitAll (q : Protected F s t T) (c : dot f (nib t T)) (m : x ∈ wires F)
    (n : x ∉ stage F) : Fits F x (image F s (project t T f) x) := by
  unfold image mode
  split
  next h =>
    intro i a u
    exact q.clear m n a (q.separate m n h a u) u
  have y := q.toGlobal.policy.fitAll c m n
  rw [Fold.image,Fold.mode,if_neg (show ¬Fold.shield F 8 x from fun h => by have : 8=7 := h.1;omega)] at y
  exact y
theorem Protected.child (q : Protected F s t T) (b : Build F P) (w : Images F P ρ)
    (m : x ∈ wires F)
    (a : Have F P x (image F s ρ x)) (v : ∀ i ∈ positions, usedAt F i y → usedAt F i x) :
    Have F P y (mode F s ρ y x) := by
  by_cases h : x ∈ stage F
  · exact given b w s y h
  by_cases l : shield F s y
  · have z : shield F s x := by
      obtain ⟨i,k,y,u⟩ := l;exact ⟨i,k,y,v _ k u⟩
    simpa only [image,mode,if_pos l,if_pos z] using a.sub v
  by_cases z : shield F s x
  · have d (i) (s : i ∈ positions) (u : usedAt F i y) : False := by
      exact l ⟨i,s,q.separate m h z s (v _ s u),u⟩
    exact ⟨fun i s u => (d i s u).elim,fun i s _ _ u _ _ => (d i s u).elim⟩
  simpa only [image,mode,if_neg l,if_neg z] using a.sub v

theorem Protected.next (q : Protected F s t T) (c : dot f (nib t T))
    (b : Build F P) (w : Images F P (project t T f))
    (m : g ∈ F) (n : val g ∉ stage F)
    (l : Have F P g.1 (image F s (project t T f) g.1))
    (h : Have F P g.2 (image F s (project t T f) g.2)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (image F s (project t T f) (val g)) ∧
      Bundle.totalCost Q + (if spare F s T g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have p := q.good
  obtain ⟨a,e⟩ := parents p m
  have u := q.child (y:=val g) b w a l fun _ s v => (p.closed _ m _ s v).1
  have v := q.child (y:=val g) b w e h fun _ s v => (p.closed _ m _ s v).2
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
end Bridge

end
end MC.Cut.Strip.Fold
