import RippleSharp
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 500000
set_option maxRecDepth 1500
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

def singles : List Nat := [2,5,6,7]

theorem onePosition (s : r ∈ singles) : Solo r := by
  simp [singles] at s
  rcases s with rfl|rfl|rfl|rfl <;> constructor <;> native_decide

/-- Four adjacent previous-stripe pairs, two current-stripe pairs,
four current-stripe triples, then the four outputs. -/
def standalone (j : Nat) : List Gate :=
  let v := fun c => bitAt c j
  let u := fun c => bitAt c (j-1)
  let A := fun c => u c ^^^ u (c+1)
  let B := fun c => v c ^^^ v (c+1)
  let T := fun c => v (c ^^^ 1) ^^^ B (if c<2 then 2 else 0)
  ([(u 0,u 1),(u 1,u 2),(u 2,u 3),(u 3,u 0),(v 0,v 1),(v 2,v 3),
    (v 1,B 2),(v 0,B 2),(v 3,B 0),(v 2,B 0),
    (A 0,T 0),(A 1,T 1),(A 2,T 2),(A 3,T 3)] : List Gate).reverse

theorem directCheck :
    ∀ j ∈ singles, wellFormed (standalone j) ∧ (standalone j).length = 14 ∧
      ∀ y ∈ primary (col j), y ∈ wires (standalone j)  := by
  have y : singles.all fun j => wellFormed (standalone j) &&
      (standalone j).length == 14 && (primary (col j)).all (wires (standalone j)).contains := by
    native_decide
  intro j m
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp y j m)
  exact ⟨(Bool.and_eq_true_iff.mp a).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2,
    fun _ l => List.contains_iff_mem.mp (List.all_eq_true.mp b _ l)⟩

theorem fromInputs (h : wellFormed G) (m : inputs ⊆ I) : containsAll I G := by
  apply Bundle.monoRun _ m
  induction G with
  | nil => trivial
  | cons g G ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp h
    exact ⟨a,b,ih w⟩

def replaceSolo (F : List Gate) (r : Nat) : Bundle.Plan :=
  ⟨F,fun i => if i = r then standalone r else F⟩

theorem direct (p : Valid F) (s : r ∈ singles) :
    Bundle.Valid (replaceSolo F r) := by
  obtain ⟨u,_,t⟩ := directCheck r s
  let P := replaceSolo F r
  have m (i) : inputs ⊆ Bundle.supply P i := fun _ a =>
    starters P _ (List.mem_cons_of_mem _ ((stageInfo p.fr).1 a))
  have w (i) : wellFormed (P.run i) := by
    change wellFormed (if i = r then standalone r else F)
    split
    · exact u
    exact p.ok.1
  refine ⟨p.ok.1,p.fr,fun i _ => fromInputs (w i) (m i),?_⟩
  intro i a x b
  have h : x ∈ wires (P.run i) := by
    change x ∈ wires (if i = r then standalone r else F)
    split
    next e => subst i;exact t _ b
    exact p.ok.2 _ ((Zones.zoneSeeds _ a).2.2 b)
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right fun y => m i y)

theorem soloAmount (s : r ∈ singles) (f : Rate) : amountIn r f = f r := by
  have e : positions = [0,1,2,3,4,5,6,7] := by decide
  simp [singles] at s
  rcases s with rfl|rfl|rfl|rfl <;> simp [amountIn,e,block,dropHigh]

theorem soloCharge (p : Valid F) (s : r ∈ singles) :
    88 + Routes.size F r ≤ routedCost F + 14 := by
  by_cases h : Routes.size F r ≤ 14
  · have := Ripple.global p;omega
  let d := fun i => if i = r then Routes.size F r - 14 else 0
  have save (i) : CanSave F i (d i) := by
    unfold d;split
    next e =>
      subst i
      refine ⟨_,rfl,direct p s,?_⟩
      rw [soloAmount s,soloAmount s]
      simp [Bundle.size,replaceSolo,(directCheck _ s).2.1];omega
    exact oldCredit p ⟨_,Flow.ordinary p _,Nat.zero_le _⟩
  have l := Trail.aggregate p _ save
  have z : (blocks.map d).sum = Routes.size F r - 14 := by
    simp [singles] at s
    rcases s with rfl|rfl|rfl|rfl <;> simp [blocks,d]
  rw [z] at l;omega

end
end MC.Cut.Strip.Ripple
