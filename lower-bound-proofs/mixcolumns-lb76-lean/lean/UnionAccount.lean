import UnionMass
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
variable {F T : List Gate} {t : Bool} {U : Word} {α : Type} [DecidableEq α]

/-- Only the zero fiber and equality of signatures are needed. -/
structure Code (α : Type) where
  key : Mask → α
  blank : α
  cancel : ∀ x y, key (x ^^^ y) = blank ↔ key x = key y

namespace Code
def lit (C : Code α) : Test := fun x => decide (C.key x ≠ C.blank)
def erase (C : Code α) (g : Gate) := C.lit g.1 && C.lit g.2 && !C.lit (val g)
def mix (C : Code α) (g : Gate) := C.lit g.1 && C.lit g.2 && C.lit (val g)
def ins (C : Code α) := (inputs.filter C.lit).length
def outs (C : Code α) (s : Bool) := ((rows s).filter C.lit).length
def erased (C : Code α) (T : List Gate) := (T.filter C.erase).length
def mixed (C : Code α) (T : List Gate) := (T.filter C.mix).length

theorem left (C : Code α) (g : Gate) (h : C.lit g.1 = false) :
    C.key (val g) = C.key g.2 := by
  rw [← C.cancel,show val g ^^^ g.2 = g.1 by unfold val;bv_decide]
  simpa [lit] using h

theorem right (C : Code α) (g : Gate) (h : C.lit g.2 = false) :
    C.key (val g) = C.key g.1 := by
  rw [← C.cancel,show val g ^^^ g.1 = g.2 by unfold val;bv_decide]
  simpa [lit] using h

theorem traffic (C : Code α) (T : List Gate) :
    ((Reverse.uses T).filter C.lit).length =
    ((T.map val).filter C.lit).length + 2*C.erased T + C.mixed T := by
  unfold erased mixed
  induction T with
  | nil => rfl
  | cons g T ih =>
    rw [show Reverse.uses (g::T) = g.1 :: g.2 :: Reverse.uses T by rfl,List.map_cons]
    simp only [List.filter_cons,erase,mix]
    have valid : (C.lit g.1 = false → C.lit (val g) = C.lit g.2) ∧
        (C.lit g.2 = false → C.lit (val g) = C.lit g.1) :=
      ⟨fun a => congrArg (fun x => decide (x ≠ C.blank)) (C.left g a),
       fun b => congrArg (fun x => decide (x ≠ C.blank)) (C.right g b)⟩
    by_cases a : C.lit g.1 = true <;> by_cases b : C.lit g.2 = true <;>
      by_cases c : C.lit (val g) = true <;>
      simp only [Bool.not_eq_true] at * <;> simp [a,b,c] at valid ⊢ <;> omega

/-- In a matched circuit every gate with two marked operands is paid
twice if it cancels their signatures, once if it mixes different signatures. -/
theorem ledger (C : Code α) (p : Duality t F T U) :
    mass (!t) T C.lit + C.ins = C.outs (!t) + 2*C.erased T + C.mixed T := by
  have perm : ((rows (!t)) ++ Reverse.uses T).Perm (inputs ++ T.map val ++ U) := by
    apply List.perm_iff_count.mpr
    intro x
    simp only [List.count_append];exact p.balance x
  have e := (perm.filter C.lit).length_eq
  simp only [List.filter_append,List.length_append] at e
  rw [C.traffic] at e
  rw [p.bill];unfold ins outs;omega

/-- Every nonzero projected output pattern missing among the inputs has
a first producer with two marked operands and a marked result. -/
theorem first (C : Code α) (wf : wellFormed T) {x : Mask} (m : x ∈ wires T)
    (a : C.key x ≠ C.blank) (b : C.key x ∉ inputs.map C.key) :
    C.key x ∈ (T.filter C.mix).map (fun g => C.key (val g)) := by
  induction T generalizing x with
  | nil => exact False.elim (b (List.mem_map.mpr ⟨x,m,rfl⟩))
  | cons g T ih =>
    obtain ⟨⟨i,j⟩,w⟩ := wf_cons.mp wf
    have sub (z) (r : z ∈ (T.filter C.mix).map (fun g => C.key (val g))) :
        z ∈ ((g::T).filter C.mix).map (fun g => C.key (val g)) := by
      rw [List.filter_cons];split
      · exact List.mem_cons_of_mem _ r
      exact r
    rcases List.mem_cons.mp m with rfl|s
    · cases u : C.lit g.1
      · rw [C.left g u] at a b ⊢;exact sub _ (ih w j a b)
      cases v : C.lit g.2
      · rw [C.right g v] at a b ⊢;exact sub _ (ih w i a b)
      exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨List.mem_cons_self,
        by rw [mix,u,v];simp [lit,a]⟩,rfl⟩
    exact sub _ (ih w s a b)

def New (C : Code α) (s : Bool) (W : List α) : Prop :=
  W.Nodup ∧ W ⊆ (rows s).map C.key ∧ C.blank ∉ W ∧ ∀ x ∈ W, x ∉ inputs.map C.key

theorem need (C : Code α) {s : Bool} (r : Run s T) {W : List α} (w : C.New s W) :
    W.length ≤ C.mixed T := by
  have a : W ⊆ (T.filter C.mix).map (fun g => C.key (val g)) := by
    intro z m
    obtain ⟨x,i,rfl⟩ := List.mem_map.mp (w.2.1 m)
    exact C.first r.1 (r.2 (List.mem_append.mpr (.inr i))) (fun e => w.2.2.1 (e ▸ m)) (w.2.2.2 _ m)
  have e := subLen w.1 a
  rw [List.length_map] at e;exact e

theorem price (C : Code α) (p : Duality t F T U) {W : List α} (w : C.New (!t) W) :
    C.outs (!t) + 2*C.erased T + W.length ≤ mass (!t) T C.lit + C.ins := by
  rw [C.ledger p];exact Nat.add_le_add_left (C.need p.dual w) _
end Code
#print axioms MC.Footprint.Code.price
end MC.Footprint
