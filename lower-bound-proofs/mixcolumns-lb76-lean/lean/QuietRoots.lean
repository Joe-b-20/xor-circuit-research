import QuietGauge

namespace MC.QuietGauge
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x k : Mask} {K : Mask → Prop} {g : Gate}

def key (x : Mask) := x &&& activeBits

def root (F : List Gate) (x : Mask) :=
  x ∈ inputs ∨ ∃ g ∈ F, charged activeBits g ∧ val g = x

/-- A root may occur many times. Here only its actual full value matters. -/
def solo (F : List Gate) (x : Mask) :=
  root F x ∧ ∀ y, root F y → key y = key x → y = x

/-- All roots at key k lie in the same Hamming ball of radius one. -/
def fits (F : List Gate) (k c : Mask) :=
  ∀ x, root F x → key x = k → free (x ^^^ c)

def admitted (F : List Gate) (K : Mask → Prop) :=
  ¬ K 0 ∧
  (∀ k, K k → ∃ c, fits F k c) ∧
  ∀ g ∈ F, charged activeBits g → ¬ K (key (val g)) → ¬ K (key g.1) ∧ ¬ K (key g.2)

def centered (F : List Gate) (k c : Mask) :=
  fits F k c ∧ ∀ x, solo F x → key x = k → c = x

private theorem centerExists (a : admitted F K) (h : K k) : ∃ c, centered F k c := by
  by_cases u : ∃ x, solo F x ∧ key x = k
  · obtain ⟨x,hx,rfl⟩ := u
    refine ⟨x,?_,?_⟩
    · intro y hy e
      rw [hx.2 y hy e]
      exact .inl (BitVec.xor_self)
    exact fun y hy e => (hx.2 _ hy.1 e).symm
  obtain ⟨c,t⟩ := a.2.1 k h
  exact ⟨c,t,fun x s e => False.elim (u ⟨x,s,e⟩)⟩

private def shift (a : admitted F K) (k : Mask) :=
  if h : K k then Classical.choose (centerExists a h) else 0

private theorem noShift (a : admitted F K) (h : ¬K k) : shift a k = 0 :=
  dif_neg h

private theorem yesShift (a : admitted F K) (h : K k) : centered F k (shift a k) := by
  rw [shift,dif_pos h]
  exact Classical.choose_spec (centerExists a h)

def vanish (F : List Gate) (K : Mask → Prop) (x : Mask) := K (key x) ∧ solo F x

/-- Count charged gates on selected keys, and entries or cancellations
    directly using a selected unambiguous root. -/
def savings (F : List Gate) (K : Mask → Prop) (g : Gate) : Bool :=
  decide ((charged activeBits g ∧ K (key (val g))) ∨ vanish F K g.1 ∨ vanish F K g.2)

private theorem zeroAt (a : admitted F K) (s : vanish F K x) :
    changeAt activeBits (shift a) x = 0 := by
  have e := (yesShift a s.1).2 _ s.2 rfl
  change x ^^^ shift a (key x) = 0
  rw [e]
  exact BitVec.xor_self

private theorem gateLaw (a : admitted F K) (m : g ∈ F) (c : charged activeBits g) :
    free (changeAt activeBits (shift a) (val g)) ∨
    shift a (val g &&& activeBits) =
      shift a (g.1 &&& activeBits) ^^^ shift a (g.2 &&& activeBits) := by
  by_cases h : K (key (val g))
  · exact .inl ((yesShift a h).1 _ (.inr ⟨g,m,c,rfl⟩) rfl)
  obtain ⟨l,r⟩ := a.2.2 _ m c h
  right
  change shift a (key (val g)) = shift a (key g.1) ^^^ shift a (key g.2)
  rw [noShift a h,noShift a l,noShift a r]
  rfl

private theorem included (a : admitted F K) (m : g ∈ F) (s : savings F K g) :
    skipped (changeAt activeBits (shift a)) g := by
  by_cases h : charged activeBits g ∧ K (key (val g))
  · have t := (yesShift a h.2).1 _ (.inr ⟨g,m,h.1,rfl⟩) rfl
    exact decide_eq_true (t.elim .inl (fun w => .inr (.inl w)))
  have add : coherent (changeAt activeBits (shift a)) g := by
    by_cases u : charged activeBits g
    · have v : ¬K (key (val g)) := fun b => h ⟨u,b⟩
      obtain ⟨l,r⟩ := a.2.2 _ m u v
      apply agrees
      change shift a (key (val g)) = shift a (key g.1) ^^^ shift a (key g.2)
      rw [noShift a v,noShift a l,noShift a r]
      rfl
    exact regular (noShift a a.1) u
  unfold coherent at add
  rcases (of_decide_eq_true s).resolve_left h with l|r
  · exact decide_eq_true (.inr (.inr (.inr (by rw [add,zeroAt a l];simp))))
  exact decide_eq_true (.inr (.inr (.inl (by rw [add,zeroAt a r];simp))))

/-- A physical bound allowing arbitrary repetitions, including selected
    repeated keys covered by the same Hamming ball. -/
theorem transfer (ok : Computes F) (a : admitted F K) :
    34 + (F.filter (savings F K)).length ≤ F.length := by
  have init (x) (m : x ∈ inputs) : free (changeAt activeBits (shift a) x) := by
    by_cases h : K (key x)
    · exact (yesShift a h).1 _ (.inl m) rfl
    change free (x ^^^ shift a (key x))
    rw [noShift a h]
    exact .inr (by simpa using m)
  have t := gauge ok (noShift a a.1) init (fun _ m c => gateLaw a m c)
  have count (G : List Gate) (d : G ⊆ F) :
      (G.filter (savings F K)).length ≤
      (G.filter (skipped (changeAt activeBits (shift a)))).length := by
    induction G with
    | nil => exact Nat.le_refl _
    | cons g G ih =>
      obtain ⟨m,d⟩ := List.cons_subset.mp d
      have b := ih d
      rw [List.filter_cons,List.filter_cons]
      by_cases s : savings F K g
      · rw [if_pos s,if_pos (included a m s)]
        simpa using b
      rw [if_neg s];split
      · exact Nat.le.step b
      exact b
  exact Nat.le_trans (Nat.add_le_add_left (count F (List.Subset.refl _)) _) t

/-- Only keys with no common center and their charged ancestors need
    to be retained. The bottom key is never translated. -/
inductive blocked (F : List Gate) : Mask → Prop where
  | bottom : blocked F 0
  | bad (k : Mask) : (¬ ∃ c, fits F k c) → blocked F k
  | left (g : Gate) : g ∈ F → charged activeBits g → blocked F (key (val g)) → blocked F (key g.1)
  | right (g : Gate) : g ∈ F → charged activeBits g → blocked F (key (val g)) → blocked F (key g.2)

theorem outsideBlocked (ok : Computes F) :
    34 + (F.filter (savings F (fun k => ¬blocked F k))).length ≤ F.length := by
  apply transfer ok
  refine ⟨fun n => n .bottom,?_,?_⟩
  · exact fun k h => Classical.byContradiction (fun bad => h (.bad k bad))
  intro g m c v
  have b := Classical.byContradiction v
  exact ⟨fun u => u (.left g m c b),fun u => u (.right g m c b)⟩

theorem allCenters (ok : Computes F) (centers : ∀ k, k ≠ 0 → ∃ c, fits F k c) :
    34 + (F.filter (savings F (fun k => k ≠ 0))).length ≤ F.length := by
  apply transfer ok
  exact ⟨fun h => h rfl,centers,fun _ _ c n => False.elim (n c.2.2)⟩

end
end MC.QuietGauge
