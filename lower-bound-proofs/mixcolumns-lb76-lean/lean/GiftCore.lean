import Std
namespace MC.Gift
abbrev Val := BitVec 8
class Seed where
  v : Val
variable [Seed]
def gift : Val := if Seed.v = 0 then 1 else Seed.v



def base : List Val := [0,gift,1,2,4,8,16,32,64,128]
def targets : List Val := [227,214,188,121]

inductive Reach (H : List Val) : Val → Prop
| base {x} : x ∈ base → Reach H x
| step {x y} : Reach H x → Reach H y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) → Reach H (x ^^^ y)


def known : List Val :=
  [gift,1,2,4,8,16,32,64,128,227,214,188,121]

private def seeds : List Val := [0,gift,1,2,4,8,16,32,64,128]
@[inline] private def start (x : Val) := seeds.contains x
@[inline] private def simple (x : Val) := seeds.any fun a => seeds.contains (a ^^^ x)
private theorem start_ok : ∀ x : Val, start x = true ↔ x ∈ seeds := fun _ => List.contains_iff_mem
private theorem soon : ∀ x ∈ seeds, ∀ y ∈ seeds, simple (x ^^^ y) = true := by
  intro x a y b;exact List.any_eq_true.mpr ⟨x,a,List.contains_iff_mem.mpr (by rw [show x ^^^ (x ^^^ y) = y by bv_decide];exact b)⟩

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
  let R := K.filter fun t => !start t
  waitFor R.length R []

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
  left
  apply (start_ok t).mp
  by_cases h : start t = true
  · exact h
  exfalso
  exact q (List.mem_filter.mpr ⟨m,by simp [h]⟩)

private theorem mem_closure {x : Val} {K : List Val} :
    x ∈ closure K ↔ x ∈ K ∧ x ∉ missing K := by
  simp [closure]

theorem closure_sub (K : List Val) : closure K ⊆ K :=
  fun _ m => (mem_closure.mp m).1

private theorem seed_mem {K : List Val} {x : Val} (m : x ∈ K) (s : x ∈ seeds) :
    x ∈ closure K :=
  mem_closure.mpr ⟨m,fun v => (missing_ok K x v).2.1 s⟩

theorem closure_base (K : List Val) (b : known ⊆ K) :
    ([gift,1,2,4,8,16,32,64,128] : List Val) ⊆ closure K := by
  have h : ∀ x ∈ ([gift,1,2,4,8,16,32,64,128] : List Val), x ∈ known ∧ x ∈ seeds := by simp [known,seeds]
  exact fun x m => seed_mem (b (h x m).1) (h x m).2

theorem closure_closed (K : List Val) (_b : known ⊆ K) {x y : Val}
    (u : x ∈ closure K) (v : y ∈ closure K) (w : x ^^^ y ∈ K) : x ^^^ y ∈ closure K := by
  obtain ⟨i,a⟩ := mem_closure.mp u
  obtain ⟨j,b⟩ := mem_closure.mp v
  exact mem_closure.mpr ⟨w,fun m => (missing_ok K _ m).2.2 x i a y j b rfl⟩

theorem complete_ok (H K : List Val) (r : ∀ t ∈ K, Reach H t)
    (hk : H ⊆ K) (b : known ⊆ K) : complete K = true := by
  have all (t : Val) (m : Reach H t) : t = 0 ∨ t ∈ closure K := by
    induction m with
    | @base x v =>
      rcases List.mem_cons.mp v with e|i
      · exact .inl e
      exact .inr (closure_base K b i)
    | @step x y _ _ u i j =>
      rcases i with rfl | i
      · simpa using j
      rcases j with rfl | j
      · simpa using Or.inr i
      have tk : targets ⊆ known := by simp [targets,known]
      exact .inr (closure_closed K b i j (u.elim (fun m => b (tk m)) (fun m => hk m)))
  apply List.isEmpty_iff.mpr
  have empty (t) (m : t ∈ missing K) : False := by
    have z := missing_ok K _ m
    rcases all t (r t z.1) with rfl|i
    · exact z.2.1 List.mem_cons_self
    exact (mem_closure.mp i).2 m
  cases h : missing K with
  | nil => rfl
  | cons t ts => exact (empty t (by rw [h]; exact List.mem_cons_self)).elim


def basic : List Val := [gift,1,2,4,8,16,32,64,128]
def vals := (List.range 256).map (BitVec.ofNat 8)

def gap (K : List Val) (t : Val) : Bool :=
  !basic.contains t && !(K.any fun x => K.contains (t ^^^ x))

def ask (K : List Val) (f : List Val → Val → Bool) :=
  match K.find? (gap K) with
  | some t => f K t
  | none =>
    let C := closure K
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

def scan : Nat → List Val → Bool
| 0,K => !complete K
| 1,K => ask K (single K (scan 0))
| n+2,K => ask K fun C t =>
    single K (scan (n+1)) C t && double K (scan n) t


set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {H K R C : List Val} {t x y : Val}

structure Available (H K R : List Val) : Prop where
  b : known ⊆ K
  r : ∀ t ∈ K, Reach H t
  z : 0 ∉ K
  covers : ∀ x, Reach H x → x ≠ 0 → x ∈ K ∨ x ∈ R

theorem Available.more (s : Available H K R) (w : Reach H x) (n : x ≠ 0) :
    Available H (x::K) (R.erase x) := by
  refine ⟨fun _ m => List.mem_cons_of_mem _ (s.b m),?_,?_,?_⟩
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

theorem Available.finish (s : Available H K R) (z : R.length ≤ 0) : complete K = true := by
  have zero : R = [] := by simpa using z
  have wk (t : Val) (w : Reach H t) : Reach K t := by
    induction w with
    | base a => exact .base a
    | @step x y u v a ih jh =>
      by_cases e : x ^^^ y = 0
      · rw [e];exact .base List.mem_cons_self
      have m := s.covers _ (.step u v a) e
      rw [zero] at m
      exact .step ih jh (.inr (m.resolve_right (by simp)))
  exact complete_ok K K (fun t m => wk t (s.r t m)) (List.Subset.refl _) s.b

def Pair (H K C : List Val) (t x y : Val) : Prop :=
  x ^^^ y = t ∧ x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ Reach H x ∧ Reach H y ∧
    (x ∈ C ∨ x ∉ K) ∧ (y ∈ C ∨ y ∉ K) ∧ (x ∉ K ∨ y ∉ K)

theorem Pair.swap (s : Pair H K C t x y) : Pair H K C t y x := by
  obtain ⟨a,b,c,d,e,f,g,h,j⟩ := s
  exact ⟨(BitVec.xor_comm _ _).trans a,c,b,Ne.symm d,f,e,h,g,j.symm⟩

theorem gapPair (s : Available H K R) (m : t ∈ K) (q : gap K t) :
    ∃ x y, Pair H K K t x y := by
  have z : t ≠ 0 := by intro e;exact s.z (e ▸ m)
  have d : ∀ u, Reach H u → u = t → ∃ x y, Pair H K K t x y := by
    intro u a
    induction a with
    | @base x b =>
      intro e;subst x
      have n : t ∈ basic := (List.mem_cons.mp b).resolve_left z
      simp [gap] at q;exact (q.1 n).elim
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

theorem first (s : Available H K R) (w : Reach H t) (k : t ∈ K) (n : t ∉ closure K) :
    ∃ u ∈ K, u ∉ closure K ∧ ∃ x y, Pair H K (closure K) u x y := by
  induction w with
  | @base x b =>
    exact (n (closure_base K s.b ((List.mem_cons.mp b).resolve_left
      (fun h => s.z (h ▸ k))))).elim
  | @step x y a b _ l r =>
    by_cases e : x = 0
    · rw [e,show (0 : Val) ^^^ y = y by bv_decide] at k n;exact r k n
    by_cases f : y = 0
    · rw [f,show x ^^^ (0 : Val) = x by bv_decide] at k n;exact l k n
    have g : x ≠ y := by intro eq;subst y;rw [BitVec.xor_self] at k;exact s.z k
    by_cases u : x ∈ closure K ∨ x ∉ K
    · by_cases v : y ∈ closure K ∨ y ∉ K
      · refine ⟨_,k,n,x,y,rfl,e,f,g,a,b,u,v,?_⟩
        rcases u with u|u
        · right;intro j;exact n (closure_closed _ s.b u (v.resolve_right (fun h => h j)) k)
        exact .inl u
      exact r (Classical.byContradiction fun h => v (.inr h)) (fun h => v (.inl h))
    exact l (Classical.byContradiction fun h => u (.inr h)) (fun h => u (.inl h))

theorem askPair (s : Available H K R) {f : List Val → Val → Bool} (a : ask K f) :
    ∃ C t x y, Pair H K C t x y ∧ f C t := by
  unfold ask at a
  split at a
  next t h =>
    obtain ⟨x,y,w⟩ := gapPair s (List.mem_of_find?_eq_some h) (List.find?_some h)
    exact ⟨K,t,x,y,w,a⟩
  next =>
    obtain ⟨ne,all⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨u,d⟩ := List.exists_mem_of_ne_nil _ (show (K.filter fun x => !(closure K).contains x) ≠ [] by
      intro z;rw [z] at ne;contradiction)
    obtain ⟨k,n⟩ := List.mem_filter.mp d
    obtain ⟨t,m,q,x,y,w⟩ := first s (s.r u k) k (by simpa using n)
    exact ⟨_,_,x,y,w,List.all_eq_true.mp all t (List.mem_filter.mpr ⟨m,by simpa using q⟩)⟩


theorem hitSingle (s : Available H K R) (p : Pair H K C t x y)
    (a : x ∈ K) {next : List Val → Bool} (b : single K next C t) :
    ∃ K' R', Available H K' R' ∧ R'.length + 1 = R.length ∧ next K' := by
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

theorem hitDouble (s : Available H K R) (p : Pair H K C t x y)
    (u : x ∉ K) (v : y ∉ K) (o : x < y) {next : List Val → Bool}
    (b : double K next t) :
    ∃ K' R', Available H K' R' ∧ R'.length + 2 = R.length ∧ next K' := by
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


theorem branch (s : Available H K R) (p : Pair H K C t x y) {a b : List Val → Bool}
    (f : single K a C t) (g : double K b t) :
    (∃ K' R', Available H K' R' ∧ R'.length + 1 = R.length ∧ a K') ∨
    (∃ K' R', Available H K' R' ∧ R'.length + 2 = R.length ∧ b K') := by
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
theorem safe (n : Nat) (s : Available H K R) (k : R.length ≤ n)
    (a : scan n K) : False := by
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

theorem initial (w : ∀ t ∈ targets, Reach H t) : Available H known H := by
  refine ⟨List.Subset.refl _,?_,?_,?_⟩
  · intro t m
    rcases (show ∀ t ∈ known, t ∈ basic ∨ t ∈ targets by simp [known,basic,targets]) t m with b|h
    · exact .base (List.mem_cons_of_mem _ b)
    exact w t h
  · have nz : gift ≠ 0 := by unfold gift;split <;> first | decide | assumption
    simp [known];exact Ne.symm nz
  intro t u nz
  cases u with
  | base m =>
    exact .inl ((show ∀ x ∈ basic, x ∈ known by simp [basic,known]) _ ((List.mem_cons.mp m).resolve_left nz))
  | step _ _ m =>
    exact m.imp_left (fun q => (show ∀ x ∈ targets, x ∈ known by simp [known,targets]) _ q)

def exhaust (b : Val) : Bool :=
  letI : Seed := ⟨b⟩
  scan 3 known
end MC.Gift
