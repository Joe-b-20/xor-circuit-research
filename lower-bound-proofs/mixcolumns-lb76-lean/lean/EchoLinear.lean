import EchoBand
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

abbrev Flag := Mask → Bool
def plus (f h : Flag) : Flag := fun x => f x ^^ h x
def unitAt (y : Mask) : Flag := fun x => x == y
def silent : Flag := fun _ => false

/-- Prescribe the value at switches. At an ordinary gate, a local
change d is paid once, even when the gate has many consumers. -/
structure Linked (I : Word) (b : Flag) (G : List Gate) (U d f : Flag) : Prop where
  init : ∀ x ∈ I, f x = false
  step : ∀ g ∈ G, val g ∉ I →
    f (val g) = if b (val g) then U (val g) else (f g.1 ^^ f g.2) ^^ d (val g)

variable {U V d a h : Flag}

theorem realise (I : Word) (b U d : Flag) (w : wellFormed F) (r : Fresh F) :
    ∃ f, Linked I b F U d f := by
  induction F with
  | nil => exact ⟨silent,fun _ _ => rfl,by simp⟩
  | cons g F ih =>
    obtain ⟨⟨l,k⟩,y⟩ := wf_cons.mp w
    obtain ⟨f,z⟩ := ih y r.2
    by_cases m : val g ∈ I
    · refine ⟨f,z.init,?_⟩
      intro h u n
      exact z.step _ ((List.mem_cons.mp u).resolve_left (by rintro rfl;contradiction)) n
    let t := if b (val g) then U (val g) else (f g.1 ^^ f g.2) ^^ d (val g)
    let f' := fun x => if x = val g then t else f x
    have prior (x) (v : x ∈ wires F) : f' x = f x := if_neg (by rintro rfl;exact r.1 v)
    refine ⟨f',?_,?_⟩
    · intro x a
      exact (if_neg (by rintro rfl;contradiction) : f' x = f x).trans (z.init _ a)
    intro h u n
    rcases List.mem_cons.mp u with rfl|u
    · rw [prior _ l,prior _ k]
      exact if_pos rfl
    have e := allWires y u
    rw [prior _ (e (by simp [eqn])),prior _ (e (by simp [eqn])),prior _ (e (by simp [eqn]))]
    exact z.step _ u n

theorem Linked.add (p : Linked I b G U d f) (q : Linked I b G V a h) :
    Linked I b G (plus U V) (plus d a) (plus f h) := by
  constructor
  · intro x m; simp [plus,p.init _ m,q.init _ m]
  intro g m n
  simp only [plus,p.step g m n,q.step g m n]
  split <;> simp [Bool.xor_left_comm,Bool.xor_comm]

theorem Linked.sum (p : Linked I b G U silent f) (q : Linked I b G V silent h) :
    Linked I b G (plus U V) silent (plus f h) := p.add q

theorem Linked.sub (p : Linked I b F U d f) (s : G ⊆ F) :
    Linked I b G U d f := ⟨p.init,fun _ m => p.step _ (s m)⟩

theorem Linked.change (p : Linked I b G U d f) (m : g ∈ G) (n : val g ∉ I)
    (o : b (val g) = false) : clash f g = d (val g) := by
  rw [clash,p.step g m n,if_neg (by simp [o])]
  cases (f g.1 ^^ f g.2) <;> cases d (val g) <;> rfl

end
end MC.Cut.Strip.Echo
