import FreeReach
import SideProof

/-! Adapt the exact one-side search to treat one chosen target as a free wire.
The base search and its closure use the same seed. -/
namespace MC.Side.SingleSeed

private def seeds : List Val := [0,1,2,4,8,16,32,48,64,80,96,112,128,144,160,176,192,208,224,240]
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

private def missing (σ : Val) (K : List Val) :=
  let R := K.filter fun t => !start t && t != σ
  waitFor R.length R [σ]

def closure (σ : Val) (K : List Val) : List Val :=
  let R := missing σ K
  K.filter fun t => !R.contains t

def complete (σ : Val) (K : List Val) : Bool := (missing σ K).isEmpty

variable {σ : Val}

private def stopped (σ : Val) (K R : List Val) : Prop :=
  ∀ t ∈ R, t ∈ K ∧ t ∉ seeds ∧ t ≠ σ ∧
    ∀ x ∈ K, x ∉ R → ∀ y ∈ K, y ∉ R → x ^^^ y ≠ t

private theorem wait_ok (K : List Val) (n : Nat) (R A : List Val)
    (fuel : R.length ≤ n)
    (s : ∀ t ∈ R, t ∈ K ∧ t ∉ seeds ∧ t ≠ σ)
    (a : ∀ t ∈ K, t ∉ R → t ∈ seeds ∨ t ∈ A) :
    stopped σ K (waitFor n R A) := by
  induction n generalizing R A with
  | zero =>
    have e : R = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e, waitFor, stopped]
  | succ n ih =>
    rw [waitFor]
    split
    · rename_i h
      intro t mt
      refine ⟨(s t mt).1,(s t mt).2.1,(s t mt).2.2,?_⟩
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

private theorem missing_ok (K : List Val) : stopped σ K (missing σ K) := by
  apply wait_ok (σ:=σ) K _ _ _ (Nat.le_refl _)
  · intro t m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨u,(fun g => by rw [(start_ok _).mpr g] at h; exact Bool.false_ne_true h),bne_iff_ne.mp j⟩
  intro t m q
  by_cases e : t = σ
  · exact .inr (List.mem_singleton.mpr e)
  left
  apply (start_ok t).mp
  by_cases h : start t = true
  · exact h
  exfalso
  exact q (List.mem_filter.mpr ⟨m,by simp [h,e]⟩)

private theorem mem_closure {x : Val} {K : List Val} :
    x ∈ closure σ K ↔ x ∈ K ∧ x ∉ missing σ K := by
  simp [closure]

theorem closure_sub (K : List Val) : closure σ K ⊆ K :=
  fun _ m => (mem_closure.mp m).1

private theorem seed_mem {K : List Val} {x : Val} (m : x ∈ K) (s : x ∈ seeds) :
    x ∈ closure σ K :=
  mem_closure.mpr ⟨m,fun v => (missing_ok (σ:=σ) K x v).2.1 s⟩

theorem closure_base (K : List Val) (b : known ⊆ K) :
    ([1,2,4,8,16,32,48,64,80,96,112,128,144,160,176,192,208,224,240] : List Val) ⊆ closure σ K := by
  have h : ∀ x ∈ ([1,2,4,8,16,32,48,64,80,96,112,128,144,160,176,192,208,224,240] : List Val), x ∈ known ∧ x ∈ seeds := by decide
  exact fun x m => seed_mem (b (h x m).1) (h x m).2

theorem closure_closed (K : List Val) (_b : known ⊆ K) {x y : Val}
    (u : x ∈ closure σ K) (v : y ∈ closure σ K) (w : x ^^^ y ∈ K) : x ^^^ y ∈ closure σ K := by
  obtain ⟨i,a⟩ := mem_closure.mp u
  obtain ⟨j,b⟩ := mem_closure.mp v
  exact mem_closure.mpr ⟨w,fun m => (missing_ok (σ:=σ) K _ m).2.2.2 x i a y j b rfl⟩

theorem closure_seed {K : List Val} {x : Val} (k : x ∈ K) (h : x ∈ [σ]) : x ∈ closure σ K :=
  mem_closure.mpr ⟨k,fun v => (missing_ok (σ:=σ) K x v).2.2.1 (List.mem_singleton.mp h)⟩

theorem complete_ok (H K : List Val) (hs : σ ∈ K) (r : ∀ t ∈ K, ReachWith H [σ] t)
    (hk : H ⊆ K) (b : known ⊆ K) : complete σ K = true := by
  have all (t : Val) (m : ReachWith H [σ] t) : t = 0 ∨ t ∈ closure σ K := by
    induction m with
    | @base x v =>
      rcases List.mem_cons.mp v with e|i
      · exact .inl e
      exact .inr (closure_base K b i)
    | @seed x h =>
      by_cases b : x ∈ K
      · exact .inr (closure_seed b h)
      exact (b ((List.mem_singleton.mp h).symm ▸ hs)).elim
    | @step x y _ _ u i j =>
      rcases i with rfl | i
      · simpa using j
      rcases j with rfl | j
      · simpa using Or.inr i
      have tk : targets ⊆ known := by decide
      exact .inr (closure_closed K b i j (u.elim (fun m => b (tk m)) (fun m => hk m)))
  apply List.isEmpty_iff.mpr
  have empty (t) (m : t ∈ missing σ K) : False := by
    have z := missing_ok (σ:=σ) K _ m
    rcases all t (r t z.1) with rfl|i
    · exact z.2.1 (by decide)
    exact (mem_closure.mp i).2 m
  cases h : missing σ K with
  | nil => rfl
  | cons t ts => exact (empty t (by rw [h]; exact List.mem_cons_self)).elim


def gap (σ : Val) (K : List Val) (t : Val) : Bool :=
  !(σ::basic).contains t && !(K.any fun x => K.contains (t ^^^ x))

def ask (σ : Val) (K : List Val) (f : List Val → Val → Bool) :=
  match K.find? (gap σ K) with
  | some t => f K t
  | none =>
    let C := closure σ K
    let R := K.filter fun x => !C.contains x
    !R.isEmpty && R.all (f C)

def single (K : List Val) (next : List Val → Bool) (C : List Val) (t : Val) :=
  C.all fun x =>
    let y := t ^^^ x
    y == 0 || K.contains y || next (y::K)

def double (K : List Val) (next : List Val → Bool) (t : Val) :=
  vals.all fun x =>
    let y := t ^^^ x
    !(x < y) || x == 0 || K.contains x || K.contains y || next (x::y::K)

def scan (σ : Val) : Nat → List Val → Bool
| 0,K => !complete σ K
| 1,K => ask σ K (single K (scan σ 0))
| n+2,K => ask σ K fun C t =>
    single K (scan σ (n+1)) C t && double K (scan σ n) t


set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {H K R C : List Val} {t x y : Val}

structure Available (σ : Val) (H K R : List Val) : Prop where
  b : known ⊆ K
  seed : σ ∈ K
  r : ∀ t ∈ K, ReachWith H [σ] t
  z : 0 ∉ K
  covers : ∀ x, ReachWith H [σ] x → x ≠ 0 → x ∈ K ∨ x ∈ R

theorem Available.more (s : Available σ H K R) (w : ReachWith H [σ] x) (n : x ≠ 0) :
    Available σ H (x::K) (R.erase x) := by
  refine ⟨fun _ m => List.mem_cons_of_mem _ (s.b m),List.mem_cons_of_mem _ s.seed,?_,?_,?_⟩
  · intro t m
    rcases List.mem_cons.mp m with rfl|q
    · exact w
    exact s.r t q
  · exact fun h => (List.mem_cons.mp h).elim (Ne.symm n) s.z
  intro t a d
  rcases s.covers t a d with b|c
  · exact .inl (List.mem_cons_of_mem _ b)
  by_cases eq : t = x
  · exact .inl (List.mem_cons.mpr (.inl eq))
  exact .inr ((List.mem_erase_of_ne eq).mpr c)

theorem Available.finish (s : Available σ H K R) (z : R.length ≤ 0) : complete σ K = true := by
  have zero : R = [] := by simpa using z
  have wk (t : Val) (w : ReachWith H [σ] t) : ReachWith K [σ] t := by
    induction w with
    | base a => exact .base a
    | seed a => exact .seed a
    | @step x y u v a ih jh =>
      by_cases e : x ^^^ y = 0
      · rw [e];exact .base List.mem_cons_self
      have m := s.covers _ (.step u v a) e
      rw [zero] at m
      exact .step ih jh (.inr (m.resolve_right (by simp)))
  exact complete_ok K K s.seed (fun t m => wk t (s.r t m)) (List.Subset.refl _) s.b

def Pair (σ : Val) (H K C : List Val) (t x y : Val) : Prop :=
  x ^^^ y = t ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ ReachWith H [σ] x ∧ ReachWith H [σ] y ∧
    (x ∈ C ∨ x ∉ K) ∧ (y ∈ C ∨ y ∉ K) ∧ (x ∉ K ∨ y ∉ K)

theorem Pair.swap (s : Pair σ H K C t x y) : Pair σ H K C t y x := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := s
  exact ⟨(BitVec.xor_comm _ _).trans a,c,b,Ne.symm d,f,e,h,g,j.symm⟩

theorem gapPair (s : Available σ H K R) (m : t ∈ K) (q : gap σ K t) :
    ∃ x y, Pair σ H K K t x y := by
  have z : t ≠ 0 := by intro e;exact s.z (e ▸ m)
  have d : ∀ u, ReachWith H [σ] u → u = t → ∃ x y, Pair σ H K K t x y := by
    intro u a
    induction a with
    | @base x b =>
      intro e;subst x
      have n : t ∈ basic := (List.mem_cons.mp b).resolve_left z
      have ng : t ∉ σ::basic := by intro k;simp [gap,k] at q
      exact (ng (List.mem_cons_of_mem _ n)).elim
    | @seed x b =>
      intro e;subst x
      have ng : t ∉ σ::basic := by intro k;simp [gap,k] at q
      exact (ng (List.mem_cons.mpr (.inl (List.mem_singleton.mp b)))).elim
    | @step x y a b _ l r =>
      intro e
      by_cases u : x = 0
      · rw [u,show (0 : Val) ^^^ y = y by bv_decide] at e;exact r e
      by_cases v : y = 0
      · rw [v,show x ^^^ (0 : Val) = x by bv_decide] at e;exact l e
      have neq : x ≠ y := by intro eq;subst y;rw [BitVec.xor_self] at e;exact z e.symm
      refine ⟨x,y,e,u,v,neq,a,b,Classical.em _,Classical.em _,?_⟩
      by_cases k : x ∈ K
      · right;intro j
        have p : K.any (fun v => K.contains (t ^^^ v)) :=
          List.any_eq_true.mpr ⟨x,k,List.contains_iff_mem.mpr (by rw [←e,show x ^^^ y ^^^ x = y by bv_decide];exact j)⟩
        simp only [gap,p,Bool.not_true,Bool.and_false] at q;contradiction
      exact .inl k
  exact d _ (s.r t m) rfl

theorem first (s : Available σ H K R) (w : ReachWith H [σ] t) (k : t ∈ K) (n : t ∉ closure σ K) :
    ∃ u ∈ K, u ∉ closure σ K ∧ ∃ x y, Pair σ H K (closure σ K) u x y := by
  induction w with
  | @base x b =>
    exact (n (closure_base K s.b ((List.mem_cons.mp b).resolve_left
      (fun h => s.z (h ▸ k))))).elim
  | @seed x b => exact (n (closure_seed k b)).elim
  | @step x y a b _ l r =>
    by_cases e : x = 0
    · rw [e,show (0 : Val) ^^^ y = y by bv_decide] at k n;exact r k n
    by_cases f : y = 0
    · rw [f,show x ^^^ (0 : Val) = x by bv_decide] at k n;exact l k n
    have g : x ≠ y := by intro eq;subst y;rw [BitVec.xor_self] at k;exact s.z k
    by_cases u : x ∈ closure σ K ∨ x ∉ K
    · by_cases v : y ∈ closure σ K ∨ y ∉ K
      · refine ⟨_,k,n,x,y,rfl,e,f,g,a,b,u,v,?_⟩
        rcases u with u|u
        · right;intro j;exact n (closure_closed _ s.b u (v.resolve_right (fun h => h j)) k)
        exact .inl u
      exact r (Classical.byContradiction fun h => v (.inr h)) (fun h => v (.inl h))
    exact l (Classical.byContradiction fun h => u (.inr h)) (fun h => u (.inl h))

theorem askPair (s : Available σ H K R) {f : List Val → Val → Bool} (a : ask σ K f) :
    ∃ C t x y, Pair σ H K C t x y ∧ f C t := by
  unfold ask at a
  split at a
  next t h =>
    obtain ⟨x,y,w⟩ := gapPair s (List.mem_of_find?_eq_some h) (List.find?_some h)
    exact ⟨K,t,x,y,w,a⟩
  next =>
    obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨u,d⟩ := List.exists_mem_of_ne_nil _ (show (K.filter fun x => !(closure σ K).contains x) ≠ [] by
      intro z;rw [z] at ne;contradiction)
    obtain ⟨k,n⟩ := List.mem_filter.mp d
    obtain ⟨t,m,q,x,y,w⟩ := first s (s.r u k) k (by simpa using n)
    exact ⟨_,_,x,y,w,List.all_eq_true.mp all t (List.mem_filter.mpr ⟨m,by simpa using q⟩)⟩


theorem hitSingle (s : Available σ H K R) (p : Pair σ H K C t x y)
    (a : x ∈ K) {next : List Val → Bool} (b : single K next C t) :
    ∃ K' R', Available σ H K' R' ∧ R'.length + 1 = R.length ∧ next K' := by
  obtain ⟨u,_,v,_,_,r,w,_,q⟩ := p
  have j := q.resolve_left (fun d => d a)
  have e := w.resolve_right (fun d => d a)
  have m := (s.covers _ r v).resolve_left j
  have f := List.all_eq_true.mp b x e
  have h : t ^^^ x = y := by rw [←u];bv_decide
  refine ⟨_,_,s.more r v,?_,?_⟩
  · rw [List.length_erase_of_mem m]
    have := List.length_pos_of_mem m;omega
  rw [h] at f
  exact (Bool.or_eq_true_iff.mp f).resolve_left fun d =>
    (Bool.or_eq_true_iff.mp d).elim (fun q => v (beq_iff_eq.mp q)) (fun q => j (List.contains_iff_mem.mp q))

theorem hitDouble (s : Available σ H K R) (p : Pair σ H K C t x y)
    (u : x ∉ K) (v : y ∉ K) (o : x < y) {next : List Val → Bool}
    (b : double K next t) :
    ∃ K' R', Available σ H K' R' ∧ R'.length + 2 = R.length ∧ next K' := by
  obtain ⟨w,z,l,d,h,r,_⟩ := p
  have ex := (s.covers _ h z).resolve_left u
  have ey := (s.covers _ r l).resolve_left v
  have em := (List.mem_erase_of_ne d).mpr ex
  have mem : x ∈ vals := (show ∀ x : Val, x ∈ vals by native_decide) _
  have f := List.all_eq_true.mp b x mem
  have e : t ^^^ x = y := by rw [←w];bv_decide
  refine ⟨_,_,(s.more r l).more h z,?_,?_⟩
  · have m := List.length_pos_of_mem em
    rw [List.length_erase_of_mem em,List.length_erase_of_mem ey]
    rw [List.length_erase_of_mem ey] at m;omega
  rw [e] at f
  simp only [o,decide_true,Bool.not_true,Bool.false_or] at f
  exact (Bool.or_eq_true_iff.mp f).resolve_left fun d =>
    (Bool.or_eq_true_iff.mp d).elim (fun a =>
      (Bool.or_eq_true_iff.mp a).elim (fun j => z (beq_iff_eq.mp j))
        (fun j => u (List.contains_iff_mem.mp j))) (fun j => v (List.contains_iff_mem.mp j))


theorem branch (s : Available σ H K R) (p : Pair σ H K C t x y) {a b : List Val → Bool}
    (f : single K a C t) (g : double K b t) :
    (∃ K' R', Available σ H K' R' ∧ R'.length + 1 = R.length ∧ a K') ∨
    (∃ K' R', Available σ H K' R' ∧ R'.length + 2 = R.length ∧ b K') := by
  by_cases m : x ∈ K
  · exact .inl (hitSingle s p m f)
  by_cases n : y ∈ K
  · exact .inl (hitSingle s p.swap n f)
  by_cases o : x < y
  · exact .inr (hitDouble s p m n o g)
  have d := p.2.2.2.1
  exact .inr (hitDouble s p.swap n m (by bv_decide) g)

/-- The scan cannot discard a state that can be generated with the indicated
    number of additional distinct values. -/
theorem safe (n : Nat) (s : Available σ H K R) (k : R.length ≤ n)
    (a : scan σ n K) : False := by
  induction n using Nat.strongRecOn generalizing K R with
  | ind n ih =>
    cases n with
    | zero =>
      rw [scan,s.finish k] at a;contradiction
    | succ n =>
      cases n with
      | zero =>
        rw [scan] at a
        obtain ⟨C,t,x,y,w,f⟩ := askPair s a
        have g : double K (fun _ => true) t := by simp [double]
        rcases branch s w f g with ⟨K',R',s',d,q⟩|⟨K',R',s',d,q⟩
        · exact ih 0 (by omega) s' (by omega) q
        omega
      | succ n =>
        rw [scan] at a
        obtain ⟨C,t,x,y,w,f⟩ := askPair s a
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp f
        rcases branch s w u v with ⟨K',R',s',d,q⟩|⟨K',R',s',d,q⟩
        · exact ih (n+1) (by omega) s' (by omega) q
        exact ih n (by omega) s' (by omega) q

theorem initial (m : σ ∈ targets) (w : ∀ t ∈ targets, ReachWith H [σ] t) : Available σ H known H := by
  refine ⟨List.Subset.refl _,(show targets ⊆ known by decide) m,?_,by decide,?_⟩
  · intro t m
    rcases (show ∀ t ∈ known, t ∈ basic ∨ t ∈ targets by native_decide) t m with b|h
    · exact .base (List.mem_cons_of_mem _ b)
    exact w t h
  intro t u nz
  cases u with
  | base m =>
    exact .inl ((show ∀ x ∈ basic, x ∈ known by native_decide) _ ((List.mem_cons.mp m).resolve_left nz))
  | seed e =>
    exact .inl ((List.mem_singleton.mp e).symm ▸ (show targets ⊆ known by decide) m)
  | step _ _ m =>
    exact m.imp_left (fun q => (show ∀ x ∈ targets, x ∈ known by native_decide) _ q)


theorem initialHelper {s : Val} (h : s ≠ 0) (w : ∀ t ∈ targets, ReachWith H [s] t) :
    Available s H (s::known) (H.erase s) := by
  refine ⟨fun _ a => List.mem_cons_of_mem _ a,List.mem_cons_self,?_,?_,?_⟩
  · intro t m
    rcases List.mem_cons.mp m with rfl|m
    · exact .seed List.mem_cons_self
    rcases (show ∀ t ∈ known, t ∈ basic ∨ t ∈ targets by native_decide) t m with b|q
    · exact .base (List.mem_cons_of_mem _ b)
    exact w t q
  · exact fun a => (List.mem_cons.mp a).elim (Ne.symm h) (by decide : 0 ∉ known)
  intro t u nz
  by_cases e : t = s
  · exact .inl (List.mem_cons.mpr (.inl e))
  cases u with
  | base m =>
    exact .inl (List.mem_cons_of_mem _ ((show ∀ x ∈ basic, x ∈ known by native_decide) _
      ((List.mem_cons.mp m).resolve_left nz)))
  | seed a => exact (e (List.mem_singleton.mp a)).elim
  | step _ _ m =>
    exact m.imp (fun q => List.mem_cons_of_mem _ ((show ∀ x ∈ targets, x ∈ known by native_decide) _ q))
      (fun q => (List.mem_erase_of_ne e).mpr q)

set_option maxHeartbeats 0
theorem checked : ∀ s ∈ targets, scan s 3 known = true := by native_decide
theorem checkedHelper : ∀ s : Val, scan s 2 (s::known) = true := by native_decide
end MC.Side.SingleSeed
namespace MC.Side
theorem oneTarget {s : Val} {H : List Val} (m : s ∈ targets)
    (w : ∀ t ∈ targets, ReachWith H [s] t) : 4 ≤ H.length := by
  apply Nat.le_of_not_gt
  intro n
  exact SingleSeed.safe 3 (SingleSeed.initial m w) (by omega) (SingleSeed.checked s m)

theorem oneHelper {s : Val} {H : List Val} (m : s ∈ H)
    (w : ∀ t ∈ targets, ReachWith H [s] t) : 4 ≤ H.length := by
  by_cases z : s = 0
  · subst s
    have t (x : Val) (a : ReachWith H [0] x) : Reach H x := by
      induction a with
      | base q => exact .base q
      | seed q => exact .base (List.mem_cons.mpr (.inl (List.mem_singleton.mp q)))
      | step _ _ p b c => exact .step b c p
    have := lower H (fun x u => t x (w x u))
    omega
  apply Nat.le_of_not_gt
  intro n
  have l : (H.erase s).length ≤ 2 := by rw [List.length_erase_of_mem m];omega
  exact SingleSeed.safe 2 (SingleSeed.initialHelper z w) l (SingleSeed.checkedHelper s)
end MC.Side
