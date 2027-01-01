import Std
namespace MC.QuietGifts
abbrev Val := BitVec 8
def targets : List Val := [227,214,188,121]
variable (hi : Bool)

/-- In either orientation give away all sixteen values on the shared stripe.
Also allow the four individual input bits on the other stripe. -/
def ready (x : Val) :=
  if hi then x < 16 ∨ x = 16 ∨ x = 32 ∨ x = 64 ∨ x = 128 else x &&& 15 = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8

instance (x : Val) : Decidable (ready hi x) := by unfold ready; split <;> infer_instance
set_option maxHeartbeats 8000000
def rankReady (f : Val → Nat) (t x : Val) :=
  ready hi x ∨ (x = 227 ∨ x = 214 ∨ x = 188 ∨ x = 121) ∧ f x < f t
def fits (a b t x y : Val) (f : Val → Nat) :=
  x ^^^ y = t ∧ (rankReady hi f t x ∨ x = a ∨ x = b) ∧
                 (rankReady hi f t y ∨ y = a ∨ y = b)
def avail (_t x : Val) (r s u v : Bool) :=
  ready hi x ∨ (x = 227 ∧ r) ∨ (x = 214 ∧ s) ∨ (x = 188 ∧ u) ∨ (x = 121 ∧ v)
def line (a b t : Val) (r s u v : Bool) :=
  avail hi t (t ^^^ a) r s u v ∨ avail hi t (t ^^^ b) r s u v ∨
    a ^^^ b = t

theorem reject (a b : Val) (d e f g h i : Bool) :
    line hi a b 227 false d e f →
    line hi a b 214 (!d) false g h →
    line hi a b 188 (!e) (!g) false i →
    line hi a b 121 (!f) (!h) (!i) false → False := by
  unfold line avail ready
  cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> bv_decide

theorem bridge (a b t x y : Val) (r s u v : Bool) (m : x ^^^ y = t)
    (q : t = 227 ∨ t = 214 ∨ t = 188 ∨ t = 121)
    (d : (t = 227 → r = false) ∧ (t = 214 → s = false) ∧ (t = 188 → u = false) ∧ (t = 121 → v = false))
    (p : avail hi t x r s u v ∨ x = a ∨ x = b)
    (k : avail hi t y r s u v ∨ y = a ∨ y = b) : line hi a b t r s u v := by
  unfold avail ready at p k
  unfold line avail ready
  cases hi <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> bv_decide

/-- The four output gates need at least three additional values, even with
    the common stripe free and arbitrarily early output reuse. -/
theorem exclude (a b : Val) (f : Val → Nat) (k : ∀ t ∈ targets, ∃ x y, fits hi a b t x y f) : False := by
  have act (t : Val) (m : t ∈ targets) (r s u v : Bool)
      (d : (t = 227 → r = false) ∧ (t = 214 → s = false) ∧ (t = 188 → u = false) ∧ (t = 121 → v = false))
      (z : (f 227 < f t → r) ∧ (f 214 < f t → s) ∧ (f 188 < f t → u) ∧ (f 121 < f t → v)) :
      line hi a b t r s u v := by
    have h (x : Val) (a : rankReady hi f t x) : avail hi t x r s u v := by
      rcases a with p|⟨p,l⟩
      · exact .inl p
      rcases p with rfl|rfl|rfl|rfl
      · exact .inr (.inl ⟨rfl,z.1 l⟩)
      · exact .inr (.inr (.inl ⟨rfl,z.2.1 l⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl,z.2.2.1 l⟩)))
      exact .inr (.inr (.inr (.inr ⟨rfl,z.2.2.2 l⟩)))
    obtain ⟨x,y,e,b1,b2⟩ := k t m
    exact bridge hi a b t x y r s u v e (by simpa only [targets,List.mem_cons,List.not_mem_nil,or_false] using m)
      d (b1.imp_left (h x)) (b2.imp_left (h y))
  apply reject hi a b (decide (f 214 < f 227)) (decide (f 188 < f 227)) (decide (f 121 < f 227))
    (decide (f 188 < f 214)) (decide (f 121 < f 214)) (decide (f 121 < f 188))
  all_goals apply act _ (by decide) <;> simp <;> omega
end MC.QuietGifts
