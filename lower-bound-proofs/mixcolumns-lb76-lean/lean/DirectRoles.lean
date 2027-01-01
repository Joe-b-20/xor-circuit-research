import GiftApply
namespace MC.Gift
set_option maxHeartbeats 8000000
def ready (x : Val) := x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 ∨ x = 16 ∨ x = 32 ∨ x = 64 ∨ x = 128
def rankReady (f : Val → Nat) (t x : Val) :=
  ready x ∨ (x = 227 ∨ x = 214 ∨ x = 188 ∨ x = 121) ∧ f x < f t
def fits (a b c t x y : Val) (f : Val → Nat) :=
  x ^^^ y = t ∧ (rankReady f t x ∨ x = a ∨ x = b ∨ x = c) ∧
                 (rankReady f t y ∨ y = a ∨ y = b ∨ y = c)
def avail (_t x : Val) (r s u v : Bool) :=
  ready x ∨ (x = 227 ∧ r) ∨ (x = 214 ∧ s) ∨ (x = 188 ∧ u) ∨ (x = 121 ∧ v)
def line (a b c t : Val) (r s u v : Bool) :=
  avail t (t ^^^ a) r s u v ∨ avail t (t ^^^ b) r s u v ∨ avail t (t ^^^ c) r s u v ∨
    a ^^^ b = t ∨ a ^^^ c = t ∨ b ^^^ c = t

theorem reject (a b c : Val) (d e f g h i : Bool) :
    line a b c 227 false d e f →
    line a b c 214 (!d) false g h →
    line a b c 188 (!e) (!g) false i →
    line a b c 121 (!f) (!h) (!i) false → False := by
  unfold line avail ready
  bv_decide

theorem bridge (a b c t x y : Val) (r s u v : Bool) (m : x ^^^ y = t)
    (q : t = 227 ∨ t = 214 ∨ t = 188 ∨ t = 121)
    (d : (t = 227 → r = false) ∧ (t = 214 → s = false) ∧ (t = 188 → u = false) ∧ (t = 121 → v = false))
    (p : avail t x r s u v ∨ x = a ∨ x = b ∨ x = c)
    (k : avail t y r s u v ∨ y = a ∨ y = b ∨ y = c) : line a b c t r s u v := by
  unfold avail ready at p k
  unfold line avail ready
  bv_decide

theorem exclude (a b c : Val) (f : Val → Nat) (k : ∀ t ∈ targets, ∃ x y, fits a b c t x y f) : False := by
  have act (t : Val) (m : t ∈ targets) (r s u v : Bool)
      (d : (t = 227 → r = false) ∧ (t = 214 → s = false) ∧ (t = 188 → u = false) ∧ (t = 121 → v = false))
      (z : (f 227 < f t → r) ∧ (f 214 < f t → s) ∧ (f 188 < f t → u) ∧ (f 121 < f t → v)) :
      line a b c t r s u v := by
    have h (x : Val) (a : rankReady f t x) : avail t x r s u v := by
      rcases a with p|⟨p,l⟩
      · exact .inl p
      rcases p with rfl|rfl|rfl|rfl
      · exact .inr (.inl ⟨rfl,z.1 l⟩)
      · exact .inr (.inr (.inl ⟨rfl,z.2.1 l⟩))
      · exact .inr (.inr (.inr (.inl ⟨rfl,z.2.2.1 l⟩)))
      exact .inr (.inr (.inr (.inr ⟨rfl,z.2.2.2 l⟩)))
    obtain ⟨x,y,e,b1,b2⟩ := k t m
    exact bridge a b c t x y r s u v e (by simpa only [targets,List.mem_cons,List.not_mem_nil,or_false] using m)
      d (b1.imp_left (h x)) (b2.imp_left (h y))
  apply reject a b c (decide (f 214 < f 227)) (decide (f 188 < f 227)) (decide (f 121 < f 227))
    (decide (f 188 < f 214)) (decide (f 121 < f 214)) (decide (f 121 < f 188))
  all_goals apply act _ (by decide) <;> simp <;> omega
end MC.Gift
