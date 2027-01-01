import QuietMap

/-!
Subtracting a selected value at each projected key. When a projected key
occurs at several roots, those roots can still be erased together if all
the residuals are inputs or zero. Other keys can be retained unchanged.
-/
namespace MC.QuietGauge
open MC.QuietMap
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {F : List Gate} {A : Mask} {γ τ : Mask → Mask} {g : Gate} {x y : Mask}

def free (x : Mask) := x = 0 ∨ x ∈ inputs

/-- Gates paid for entirely by freely available values or one operand. -/
def skipped (τ : Mask → Mask) (g : Gate) :=
  decide (τ (val g) = 0 ∨ τ (val g) ∈ inputs ∨ τ (val g) = τ g.1 ∨ τ (val g) = τ g.2)

def coherent (τ : Mask → Mask) (g : Gate) :=
  τ (val g) = τ g.1 ^^^ τ g.2

def rebuild (τ : Mask → Mask) : List Gate → List Gate
  | [] => []
  | g::gs => if skipped τ g then rebuild τ gs else (τ g.1,τ g.2)::rebuild τ gs

private theorem pay (τ : Mask → Mask) (F : List Gate) :
    (rebuild τ F).length + (F.filter (skipped τ)).length = F.length := by
  induction F with
  | nil => rfl
  | cons g F ih =>
    rw [rebuild,List.filter_cons]
    split <;> simp only [List.length_cons] <;> omega

private theorem ready (wf : wellFormed F) (init : ∀ x ∈ inputs, free (τ x))
    (law : ∀ g ∈ F, free (τ (val g)) ∨ coherent τ g) :
    wellFormed (rebuild τ F) ∧
      ∀ x ∈ wires F, τ x = 0 ∨ τ x ∈ wires (rebuild τ F) := by
  induction F with
  | nil => exact ⟨rfl,init⟩
  | cons g F ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    obtain ⟨f,t⟩ := ih w (fun _ m => law _ (List.mem_cons_of_mem _ m))
    have a := t _ l
    have b := t _ r
    rw [rebuild]
    split
    next s =>
      refine ⟨f,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · rcases of_decide_eq_true s with z|i|h|h
        · exact .inl z
        · exact .inr (List.mem_append_right _ i)
        · rw [h]; exact a
        rw [h]; exact b
      exact t _ m
    next s =>
      have h : ¬(τ (val g) = 0 ∨ τ (val g) ∈ inputs ∨ τ (val g) = τ g.1 ∨ τ (val g) = τ g.2) :=
        fun k => s (decide_eq_true k)
      have e : τ (val g) = τ g.1 ^^^ τ g.2 :=
        (law _ List.mem_cons_self).resolve_left
          (fun p => h (p.elim Or.inl (fun v => .inr (.inl v))))
      have p : τ g.1 ≠ 0 := fun z => h (.inr (.inr (.inr (by simp [e,z]))))
      have q : τ g.2 ≠ 0 := fun z => h (.inr (.inr (.inl (by simp [e,z]))))
      refine ⟨wf_cons.mpr ⟨⟨a.resolve_left p,b.resolve_left q⟩,f⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|m
      · rw [e];exact .inr List.mem_cons_self
      exact (t _ m).imp_right (List.mem_cons_of_mem _)

/-- Any such transformation bounds the physical length directly. -/
theorem price (wf : wellFormed F) (rows : targets ⊆ wires F)
    (init : ∀ x ∈ inputs, free (τ x))
    (law : ∀ g ∈ F, free (τ (val g)) ∨ coherent τ g)
    (fixRows : ∀ x ∈ targets, τ x = x) :
    34 + (F.filter (skipped τ)).length ≤ F.length := by
  obtain ⟨w,t⟩ := ready wf init law
  have sub : targets ⊆ wires (rebuild τ F) := by
    intro x m
    have a := t _ (rows m)
    rw [fixRows _ m] at a
    exact a.resolve_left (bne_iff_ne.mp (List.all_eq_true.mp (show targets.all (· != 0) by native_decide) _ m))
  have := lower34 w sub
  have := pay τ F
  omega

def changeAt (A : Mask) (γ : Mask → Mask) (x : Mask) := x ^^^ γ (x &&& A)

def charged (A : Mask) (g : Gate) :=
  g.1 &&& A ≠ 0 ∧ g.2 &&& A ≠ 0 ∧ val g &&& A ≠ 0

theorem agrees (e : γ (val g &&& A) = γ (g.1 &&& A) ^^^ γ (g.2 &&& A)) :
    coherent (changeAt A γ) g := by
  unfold coherent changeAt
  rw [e]
  unfold val
  bv_decide

theorem regular (z : γ 0 = 0) (n : ¬charged A g) :
    coherent (changeAt A γ) g := by
  apply agrees
  by_cases l : g.1 &&& A = 0
  · rw [show val g &&& A = g.2 &&& A by unfold val;bv_decide,l,z];simp
  by_cases r : g.2 &&& A = 0
  · rw [show val g &&& A = g.1 &&& A by unfold val;bv_decide,r,z];simp
  have a : val g &&& A = 0 := by
    apply Classical.byContradiction; intro q
    exact n ⟨l,r,q⟩
  rw [a,z,show g.1 &&& A = g.2 &&& A by unfold val at a;bv_decide,BitVec.xor_self];rfl

def activeBits : Mask := 0x89898989

/-- A choice of translation for each projected key only needs checking at
charged gates. Entries and cancellations obey the equation automatically. -/
theorem gauge (ok : Computes F) (z : γ 0 = 0)
    (init : ∀ x ∈ inputs, free (changeAt activeBits γ x))
    (roots : ∀ g ∈ F, charged activeBits g →
      free (changeAt activeBits γ (val g)) ∨
      γ (val g &&& activeBits) = γ (g.1 &&& activeBits) ^^^ γ (g.2 &&& activeBits)) :
    34 + (F.filter (skipped (changeAt activeBits γ))).length ≤ F.length := by
  have req : targets ⊆ wires F := fun x m => ok.2 x ((show targets ⊆ outputs by native_decide) m)
  apply price ok.1 req init
  · intro g m
    by_cases c : charged activeBits g
    · exact (roots _ m c).imp_right (fun e => agrees e)
    exact .inr (regular z c)
  intro x m
  have : x &&& activeBits = 0 := beq_iff_eq.mp (List.all_eq_true.mp (show targets.all (fun x => x &&& activeBits == 0) by native_decide) _ m)
  rw [changeAt,this,z];simp

end MC.QuietGauge
