import TailCore
namespace MC.Tail
def known : List Val :=
  [1,2,4,8,16,32,64,128,48,96,192,144,227,214,188,121]

private def seeds : List Val := [0,1,2,4,8,16,32,64,128,48,96,192,144]
private def starter := Array.ofFn fun i : Fin 256 => seeds.contains (BitVec.ofFin i)
private def direct := Array.ofFn fun i : Fin 256 =>
  seeds.any fun a => seeds.contains (a ^^^ BitVec.ofFin i)

@[inline] private def start (x : Val) := starter[x.toNat]!
@[inline] private def simple (x : Val) := direct[x.toNat]!

private theorem start_ok : ∀ x : Val, start x = true ↔ x ∈ seeds := by native_decide
private theorem soon : ∀ x ∈ seeds, ∀ y ∈ seeds, simple (x ^^^ y) = true := by native_decide

@[inline] private def can (A : List Val) (t : Val) : Bool :=
  simple t || A.any fun a => start (a ^^^ t) || A.contains (a ^^^ t)

private theorem can_of {A : List Val} {x y : Val}
    (a : x ∈ seeds ∨ x ∈ A) (b : y ∈ seeds ∨ y ∈ A) : can A (x ^^^ y) := by
  rw [can, Bool.or_eq_true, List.any_eq_true]
  rcases a with u|u <;> rcases b with v|v
  · exact .inl (soon _ u _ v)
  · exact .inr ⟨y,v,by rw [show y ^^^ (x ^^^ y) = x by bv_decide, (start_ok x).mpr u]; rfl⟩
  · exact .inr ⟨x,u,by rw [show x ^^^ (x ^^^ y) = y by bv_decide, (start_ok y).mpr v]; rfl⟩
  exact .inr ⟨x,u,by rw [show x ^^^ (x ^^^ y) = y by bv_decide, List.contains_iff_mem.mpr v]; simp⟩

private def waitFor : Nat → List Val → List Val → List Val
  | 0, R, _ => R
  | n+1, R, A =>
    match R.find? (can A) with
    | none => R
    | some t => waitFor n (R.filter fun u => u != t) (t :: A)

private def missing (K : List Val) :=
  let R := K.filter fun t => !start t && !(t < 16)
  waitFor R.length R (K.filter (fun t => decide (t < 16)))

def closure (K : List Val) : List Val :=
  let R := missing K
  K.filter fun t => !R.contains t

def complete (K : List Val) : Bool := (missing K).isEmpty

private def stopped (K R : List Val) : Prop :=
  ∀ t ∈ R, t ∈ K ∧ t ∉ seeds ∧
    ∀ x ∈ K, x ∉ R → ∀ y ∈ K, y ∉ R → x ^^^ y ≠ t

private theorem wait_ok (K : List Val) (n : Nat) (R A : List Val)
    (fuel : R.length ≤ n)
    (s : ∀ t ∈ R, t ∈ K ∧ t ∉ seeds)
    (a : ∀ t ∈ K, t ∉ R → t ∈ seeds ∨ t ∈ A) :
    stopped K (waitFor n R A) := by
  induction n generalizing R A with
  | zero =>
    have e : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e, waitFor, stopped]
  | succ n ih =>
    rw [waitFor]
    split
    · rename_i h
      intro t mt
      refine ⟨(s t mt).1,(s t mt).2,?_⟩
      intro x i u y j v e
      apply List.find?_eq_none.mp h _ mt
      rw [← e]
      exact can_of (a x i u) (a y j v)
    rename_i t h
    apply ih
    · have d : (R.filter fun z => z != t).length < R.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨t,List.mem_of_find?_eq_some h,by simp⟩
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le d fuel)
    · exact fun u m => s u (List.mem_filter.mp m).1
    intro u m q
    by_cases c : u = t
    · exact .inr (List.mem_cons.mpr (.inl c))
    exact (a u m (fun g => q (List.mem_filter.mpr ⟨g,bne_iff_ne.mpr c⟩))).imp_right
      (List.mem_cons_of_mem _)

private theorem missing_ok (K : List Val) : stopped K (missing K) := by
  apply wait_ok K _ _ _ (Nat.le_refl _)
  · intro t m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    exact ⟨u,fun g => by rw [(start_ok _).mpr g] at v; contradiction⟩
  intro t m q
  by_cases h : start t = true
  · exact .inl ((start_ok t).mp h)
  by_cases a : t < 16
  · exact .inr (List.mem_filter.mpr ⟨m,decide_eq_true a⟩)
  exact (q (List.mem_filter.mpr ⟨m,by rw [decide_eq_false a];simp [h]⟩)).elim

private theorem waitSub (n : Nat) (R A : List Val) : waitFor n R A ⊆ R := by
  induction n generalizing R A with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [waitFor]
    split
    · exact List.Subset.refl _
    next t _ => exact fun _ u => (List.mem_filter.mp (ih _ _ u)).1

private theorem mem_closure {x : Val} {K : List Val} :
    x ∈ closure K ↔ x ∈ K ∧ x ∉ missing K := by
  simp [closure]

theorem closure_sub (K : List Val) : closure K ⊆ K :=
  fun _ m => (mem_closure.mp m).1

private theorem seed_mem {K : List Val} {x : Val} (m : x ∈ K) (s : x ∈ seeds) :
    x ∈ closure K :=
  mem_closure.mpr ⟨m,fun v => (missing_ok K x v).2.1 s⟩

theorem closure_base (K : List Val) (b : known ⊆ K) :
    ([1,2,4,8,16,32,64,128] : List Val) ⊆ closure K := by
  have h : ∀ x ∈ ([1,2,4,8,16,32,64,128] : List Val), x ∈ known ∧ x ∈ seeds := by decide
  exact fun x m => seed_mem (b (h x m).1) (h x m).2

theorem closure_closed (K : List Val) (_b : known ⊆ K) {x y : Val}
    (u : x ∈ closure K) (v : y ∈ closure K) (w : x ^^^ y ∈ K) : x ^^^ y ∈ closure K := by
  obtain ⟨i,a⟩ := mem_closure.mp u
  obtain ⟨j,b⟩ := mem_closure.mp v
  exact mem_closure.mpr ⟨w,fun m => (missing_ok K _ m).2.2 x i a y j b rfl⟩

theorem closure_pure (K : List Val) {x : Val} (u : x ∈ K) (v : x < 16) :
    x ∈ closure K := by
  refine mem_closure.mpr ⟨u,?_⟩
  intro h
  unfold missing at h
  have m := (List.mem_filter.mp (waitSub _ _ _ h)).2
  rw [decide_eq_true v] at m;exact Bool.noConfusion (Bool.and_eq_true_iff.mp m).2

theorem complete_ok (H K : List Val) (r : ∀ t ∈ K, Reach H t)
    (hk : H ⊆ K) (b : known ⊆ K) : complete K = true := by
  have all (t : Val) (m : Reach H t) : t = 0 ∨ t ∈ closure K := by
    induction m with
    | @base x v =>
      rcases List.mem_cons.mp v with e|i
      · exact .inl e
      exact .inr (closure_base K b i)
    | pure h m => exact .inr (closure_pure K (hk m) h)
    | @step x y _ _ u i j =>
      rcases i with rfl | i
      · simpa using j
      rcases j with rfl | j
      · simpa using Or.inr i
      have tk : targets ⊆ known := by decide
      exact .inr (closure_closed K b i j (u.elim (fun m => b (tk m)) (fun m => hk m)))
  apply List.isEmpty_iff.mpr
  have empty (t) (m : t ∈ missing K) : False := by
    have z := missing_ok K _ m
    rcases all t (r t z.1) with rfl|i
    · exact z.2.1 (by decide)
    exact (mem_closure.mp i).2 m
  cases h : missing K with
  | nil => rfl
  | cons t ts => exact (empty t (by rw [h]; exact List.mem_cons_self)).elim

end MC.Tail
