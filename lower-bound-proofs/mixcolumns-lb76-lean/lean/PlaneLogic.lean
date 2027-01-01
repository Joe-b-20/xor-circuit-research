import PlaneCheck
namespace MC.Plane
set_option maxHeartbeats 4000000

def exchange (a b i : Nat) := if i = a then b else if i = b then a else i
theorem exchange_inj (a b : Nat) : Function.Injective (exchange a b) := by
  intro i j h
  unfold exchange at h
  split at h <;> split at h <;> try split at h <;> try split at h
  all_goals omega

/-- Renaming colors globally by transpositions makes the next item
either an old index or the next free one. No locality is assumed. -/
theorem reach (xs : List Nat) (seen : List Nat) (f : Nat → Nat) (m : Nat)
    (inj : Function.Injective f)
    (small : ∀ x ∈ seen, f x < m)
    (ok : casesOf xs.length m (seen.map f) = true) :
    ∃ g, Function.Injective g ∧ endCheck ((seen.reverse ++ xs).map g) = true := by
  induction xs generalizing seen f m with
  | nil =>
    exact ⟨f,inj,by simpa [casesOf,List.map_reverse] using ok⟩
  | cons x xs ih =>
    rw [List.length_cons,casesOf,List.all_eq_true] at ok
    let g := exchange (f x) (min m (f x)) ∘ f
    have ext (y : Nat) (hy : y ∈ seen) : g y = f y := by
      have sm := small y hy
      simp only [g,Function.comp_apply,exchange]
      split <;> try split <;> omega
      all_goals omega
    have hx : g x = min m (f x) := by simp [g,exchange]
    have hg : Function.Injective g := (exchange_inj ..).comp inj
    have hi : g x ∈ List.range (m+1) := List.mem_range.mpr (by omega)
    have test := ok (g x) hi
    have small' : ∀ y ∈ x::seen, g y < max m (g x+1) := by
      intro y hy
      rcases List.mem_cons.mp hy with rfl|h
      · omega
      · rw [ext y h]
        have := small y h
        omega
    have same : seen.map g = seen.map f := List.map_congr_left ext
    obtain ⟨a,ha,h⟩ := ih (x::seen) g _ hg small' (by rw [List.map_cons,same]; exact test)
    exact ⟨a,ha,by simpa using h⟩

theorem renameAll (T P N : Four) :
    ∃ f, Function.Injective f ∧ localCheck (T.map f) (P.map f) (N.map f) = true := by
  obtain ⟨g,ig,hg⟩ := reach (T.list ++ P.list ++ N.list) [] id 0
    (fun {_ _} h => h) (by simp) verified
  exact ⟨g,ig,hg⟩

variable {f : Nat → Nat}

theorem idx_map (inj : Function.Injective f) (xs : List Nat) (x : Nat) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases e : y = x
    · subst y; simp
    · have d : f y ≠ f x := fun q => e (inj q)
      simp [List.idxOf_cons,beq_false_of_ne d,beq_false_of_ne e,ih]

theorem stamp_map (inj : Function.Injective f) (xs : List Nat) :
    stamp (xs.map f) = stamp xs := by
  rw [stamp,List.foldl_map]
  simp only [idx_map inj,stamp]

theorem fresh_map (inj : Function.Injective f) (xs ys : List Nat) :
    fresh (xs.map f) (ys.map f) = fresh xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    have mem : f x ∈ ys.map f ↔ x ∈ ys := by
      rw [List.mem_map]
      exact ⟨fun ⟨y,hy,h⟩ => inj h ▸ hy, fun m => ⟨x,m,rfl⟩⟩
    rw [List.map_cons,fresh,← List.map_cons,ih,fresh]
    simp only [mem]

theorem list_map (X : Four) : (X.map f).list = X.list.map f := rfl

def Legal (T P N : Four) (tap : Bool) :=
  ∀ f : Nat → Nat, test (T.map f) (P.map f) (N.map f) tap = true

theorem certify {T P N : Four} {tap : Bool} (leg : Legal T P N tap) :
    (T = P → fresh T.list [] ≤ bound T P 0) ∧
    (tap = false → T = N → bound T P 7 ≤ 8) ∧
    (∀ j, j < 7 → tapped j = tap → 0 < bound T P j →
      bound T P j + gain T P N ≤ bound T N (j+1)) := by
  obtain ⟨g,ig,ok⟩ := renameAll T P N
  have step := leg g
  rw [localCheck,Bool.or_eq_true] at ok
  have u : upper (T.map g) (P.map g) (N.map g) = true := by
    apply ok.resolve_left
    cases tap <;> simp [step]
  have r (X Y : Four) : hints (X.map g) (Y.map g) = hints X Y := by
    rw [hints,list_map,list_map,← List.map_append,stamp_map ig]; rfl
  have s : gain (T.map g) (P.map g) (N.map g) = gain T P N := by
    rw [gain,list_map,list_map,list_map,← List.map_append,fresh_map ig]; rfl
  have t : fresh (T.map g).list [] = fresh T.list [] := fresh_map ig T.list []
  simp only [upper,s,r,t,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    List.all_eq_true,List.mem_range] at u
  constructor
  · intro eq
    exact u.1.1.resolve_left (fun h => h (congrArg (Four.map g) eq))
  constructor
  · intro eq e
    subst tap
    subst N; simpa [step,bound] using u.1.2
  · intro j hj eq pos
    have val := u.2 j hj
    have eq' : (if tapped j then test (T.map g) (P.map g) (N.map g) true
         else test (T.map g) (P.map g) (N.map g) false) = true := by
      rw [eq]; cases tap <;> exact step
    have nz : atStep (hints T P) j ≠ 0 := Nat.ne_of_gt pos
    simpa [eq',nz,bound] using val

#print axioms MC.Plane.certify
end MC.Plane
