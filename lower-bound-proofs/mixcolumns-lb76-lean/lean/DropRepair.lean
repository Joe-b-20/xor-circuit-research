import TriConnect
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {s k t u v i : Nat} {X : Mask} {f : Nib} {P Q : Bundle.Plan}
variable {I : Word} {G : List Gate} {ρ : Mask → Mask}

def trim (s k i : Nat) (x : Mask) : Mask :=
  if block i = s then erase k x else x

def configs : List (Nat × Nat) :=
  [(0,7),(2,1),(2,2),(3,7),(5,4),(7,7)]

theorem eligible (op : options s u v) (ek : k = shared s u v) : (s,k) ∈ configs := by
  subst k;unfold options at op
  rcases op with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · simp [shared,configs]
  · by_cases e : u = 0 ∨ v = 0 <;> simp [shared,configs,e]
  · simp [shared,configs]
  · simp [shared,configs]
  · simp [shared,configs]

theorem uniqueRest : ∀ c ∈ configs, ∀ i ∈ positions, block i = c.1 →
    ∀ x ∈ primary (col i), erase c.2 x ≠ 0 ∧
    ∀ j ∈ positions, block j = c.1 → ∀ y ∈ primary (col j),
      erase c.2 x = erase c.2 y → x = y := by
  have v : configs.all fun c => positions.all fun i =>
      block i != c.1 || (primary (col i)).all fun x =>
      erase c.2 x != 0 && positions.all fun j =>
      block j != c.1 || (primary (col j)).all fun y =>
      erase c.2 x != erase c.2 y || x == y := by native_decide
  intro c mc i mi e x mx
  have h := List.all_eq_true.mp (List.all_eq_true.mp v _ mc) _ mi
  rw [e,bne_self_eq_false,Bool.false_or] at h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h _ mx)
  refine ⟨bne_iff_ne.mp a,?_⟩
  intro j mj f y my eq
  have d := List.all_eq_true.mp b _ mj
  rw [f,bne_self_eq_false,Bool.false_or] at d
  have o := List.all_eq_true.mp d _ my
  rw [eq,bne_self_eq_false,Bool.false_or] at o
  exact beq_iff_eq.mp o

theorem exception (op : options s u v) (ek : k = shared s u v) (ts : t ∈ positions)
    (ne : k ≠ t) (lx : localTo t X) (f : Nib) :
    ∃ a : Mask, ∀ i ∈ positions, block i = s → ∀ x ∈ primary (col i),
      localTo k (project t X f x) → project t X f x = a := by
  have law := uniqueRest _ (eligible op ek)
  have split (i) (h : i ∈ positions) (e : block i = s) (x) (m : x ∈ primary (col i))
      (a : localTo k (project t X f x)) : erase k x = X := by
    have n : erase k x ≠ 0 := (law i h e x m).1
    have p : k ∈ positions := ek.symm ▸ keyIn s u v
    have d := stripeApart p ts ne
    unfold erase at n ⊢;unfold localTo at a lx;unfold project at a
    split at a <;> bv_decide
  by_cases z : ∃ i ∈ positions, block i = s ∧ ∃ x ∈ primary (col i), localTo k (project t X f x)
  · obtain ⟨i,h,e,x,m,a⟩ := z
    refine ⟨project t X f x,?_⟩
    intro j w b y r l
    have eq := (law j w b y r).2 i h e x m ((split j w b y r l).trans (split i h e x m a).symm)
    exact congrArg (project t X f) eq
  exact ⟨0,fun i h e x m a => (z ⟨i,h,e,x,m,a⟩).elim⟩

/-- Ordered generators for the four k-parts needed in an entire block.
The two paired blocks share the same four adjacent sums at both outputs. -/
def plan (s k : Nat) : List Gate :=
  let pairs : List (Nib × Nib) := if s = k then
    [(1,2),(4,8),(3,4),(3,8),(12,1),(12,2)]
    else [(1,2),(2,4),(4,8),(8,1)]
  pairs.map (fun p => (spread k p.1,spread k p.2))

def needed (s i : Nat) := if block i = s then (primary (col i)).length else 0

theorem planCheck : ∀ c ∈ configs, let L := plan c.1 c.2
    readyList (0::inputs) L ∧ L.length + (positions.map (needed c.1)).sum ≤ 12 ∧
    ∀ i ∈ positions, block i = c.1 → ∀ x ∈ primary (col i),
      x &&& stripe c.2 ∈ L.map val := by
  have v : configs.all fun c =>
      let L := plan c.1 c.2
      readyList (0::inputs) L && decide (L.length + (positions.map (needed c.1)).sum ≤ 12) &&
      positions.all fun i => block i != c.1 || (primary (col i)).all fun x =>
        (L.map val).contains (x &&& stripe c.2) := by native_decide
  intro c mc
  obtain ⟨h,w⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp v c mc)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨a,of_decide_eq_true b,?_⟩
  intro i mi e x mx
  have d := List.all_eq_true.mp w _ mi
  rw [e,bne_self_eq_false,Bool.false_or] at d
  exact List.contains_iff_mem.mp (List.all_eq_true.mp d _ mx)

theorem extendList (b : Build [] P) (a : I ⊆ top P) (w : readyList I G) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ G.map val ++ I ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + G.length := by
  induction G generalizing I P with
  | nil => exact ⟨P,b,stays _,a,by simp⟩
  | cons g G ih =>
    simp only [readyList,Bool.and_eq_true,List.contains_iff_mem] at w
    obtain ⟨⟨⟨l,r⟩,h⟩,u⟩ := w
    obtain ⟨R,d,e,v,t⟩ := b.extendBase (a l) (a r) h
    have k : val g::I ⊆ top R := List.cons_subset.mpr ⟨v,fun _ m => e.base (a m)⟩
    obtain ⟨Q,c,f,o,cap⟩ := ih d k u
    refine ⟨Q,c,grow e f,?_,by rw [List.length_cons];omega⟩
    intro x m
    rw [List.map_cons,List.cons_append] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact f.base v
    exact o (List.mem_append.mpr ((List.mem_append.mp m).imp_right
      fun n => List.mem_cons_of_mem _ n))

theorem restoreRow (b : Build [] P) (h : i ∈ positions)
    (out : ∀ x ∈ I, erase k (ρ x) ∈ Bundle.stock P i)
    (add : ∀ x ∈ I, ρ x &&& stripe k ∈ top P) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ (∀ x ∈ I, ρ x ∈ Bundle.stock Q i) ∧
    Bundle.totalCost Q ≤ Bundle.totalCost P + I.length := by
  induction I with
  | nil => exact ⟨P,b,stays _,by simp,by simp⟩
  | cons x I ih =>
    obtain ⟨Q,c,l,y,w⟩ := ih (fun _ m => out _ (List.mem_cons_of_mem _ m))
      (fun _ m => add _ (List.mem_cons_of_mem _ m))
    obtain ⟨R,r,z,a,d⟩ := c.extendAt h (l.store i (out x List.mem_cons_self))
      (here Q i (l.base (add x List.mem_cons_self)))
    have e : erase k (ρ x) ^^^ (ρ x &&& stripe k) = ρ x := by unfold erase;bv_decide
    rw [e] at a
    refine ⟨R,r,grow l z,?_,by rw [List.length_cons];omega⟩
    intro q m
    rcases List.mem_cons.mp m with rfl|m
    · exact a
    exact z.store i (y _ m)

theorem restoreAll (b : Build [] P) (L : List Nat) (sub : L ⊆ positions)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (ρ x) ∈ Bundle.stock P i)
    (add : ∀ i ∈ positions, block i = s → ∀ x ∈ primary (col i), ρ x &&& stripe k ∈ top P) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ (∀ i ∈ L, ∀ x ∈ primary (col i), ρ x ∈ Bundle.stock Q i) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + (L.map (needed s)).sum := by
  induction L with
  | nil => exact ⟨P,b,stays _,by simp,by simp⟩
  | cons i L ih =>
    obtain ⟨p,t⟩ := List.cons_subset.mp sub
    obtain ⟨Q,c,l,y,w⟩ := ih t
    have step : ∃ R, Build [] R ∧ Extends Q R ∧
        (∀ x ∈ primary (col i), ρ x ∈ Bundle.stock R i) ∧
        Bundle.totalCost R ≤ Bundle.totalCost Q + needed s i := by
      by_cases e : block i = s
      · rw [needed,if_pos e]
        exact restoreRow c p (k:=k)
          (fun x m => l.store i (by simpa [trim,e] using out i p x m))
          (fun x m => l.base (add i p e x m))
      exact ⟨Q,c,stays _,fun x m => l.store i (by simpa [trim,e] using out i p x m),by omega⟩
    obtain ⟨R,r,z,a,d⟩ := step
    refine ⟨R,r,grow l z,?_,by rw [List.map_cons,List.sum_cons];omega⟩
    intro j m x n
    rcases List.mem_cons.mp m with rfl|m
    · exact a x n
    exact z.store j (y j m x n)

theorem restoreBlock (b : Build [] P) (op : options s u v) (ek : k = shared s u v)
    (ts : t ∈ positions) (ne : k ≠ t) (lx : localTo t X)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i),
      trim s k i (project t X f x) ∈ Bundle.stock P i) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q (project t X f) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 12 := by
  obtain ⟨r,n,h⟩ := planCheck _ (eligible op ek)
  change (plan s k).length + (positions.map (needed s)).sum ≤ 12 at n
  obtain ⟨Q,c,l,y,w⟩ := extendList b (inputTop b) (G:=plan s k) r
  have d := stripeApart (show k ∈ positions from ek.symm ▸ keyIn s u v) ts ne
  have add (i) (a : i ∈ positions) (e : block i = s) (x) (m : x ∈ primary (col i)) :
      project t X f x &&& stripe k ∈ top Q := by
    have eq : project t X f x &&& stripe k = x &&& stripe k := by
      unfold localTo at lx;unfold project;split <;> bv_decide
    rw [eq];exact y (List.mem_append_left _ (h i a e x m))
  obtain ⟨R,z,v,q,w1⟩ := restoreAll c positions (List.Subset.refl _)
    (fun i a x m => l.store i (out i a x m)) add
  exact ⟨R,z,(grow l v).base,q,by omega⟩

end
end MC.Cut.Strip.Fold.Triad.Drop
