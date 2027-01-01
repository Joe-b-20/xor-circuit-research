import DualImpulse
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 5600000
set_option maxRecDepth 6000
variable {gs : List Gate} {t : Bool} {U W : Word} {g : Gate} {x : Mask}

def transposedRows := rows true
def cachedRows (t : Bool) := if t then transposedRows else outputs
theorem cache_eq (t : Bool) : cachedRows t = rows t := by cases t <;> rfl

def read (t : Bool) (z x : Mask) : Bool :=
  if x ∈ inputs then false else z.getLsbD ((cachedRows t).idxOf x)
def signal (t : Bool) (w : Word) (z : Mask) := parity (read t z) w

theorem unitRead (t : Bool) (x : Mask) (i : x ∈ core t) (y : Mask) (j : y ∈ core t) (h : y ∉ inputs) :
    read t (originKey t y) x = (x == y) := by
  have H : (core t).all (fun x => (core t).all (fun y =>
      (inputs.contains y || (read t (originKey t y) x == (x == y))))) :=
    by cases t <;> native_decide
  have u := List.all_eq_true.mp (List.all_eq_true.mp H _ i) _ j
  simpa only [show inputs.contains y = false by simp [h],Bool.false_or,beq_iff_eq] using u

theorem offBoard (A : Board) (m : x ∉ primary A) : vector A x = 0 := by
  induction A with
  | nil => rfl
  | cons p A ih =>
    simp only [primary,List.map_cons,List.mem_cons,not_or] at m
    rw [vecCons,addV,ih m.2]
    simp [unitV,Ne.symm m.1]

theorem away (m : x ∉ core t) : originKey t x = 0 := by
  obtain ⟨a,_,c,_⟩ := endpoints t
  unfold originKey
  rw [addV,offBoard _ (by rw [a];exact fun i => m (List.mem_append.mpr (.inr i))),
    offBoard _ (by rw [c];exact fun i => m (List.mem_append.mpr (.inl i))),BitVec.xor_self];rfl

theorem readAdd (t : Bool) (x y z : Mask) :
    read t (y ^^^ z) x = (read t y x ^^ read t z x) := by
  unfold read;split <;> simp

theorem signalAdd (t : Bool) (W : Word) : Additive (signal t W) := by
  intro x y
  induction W with
  | nil => rfl
  | cons h W ih =>
    simp only [signal,parity,List.foldr_cons] at *
    rw [readAdd,ih]
    bv_decide

theorem response (n : W.Nodup) (m : x ∈ core t) {f : Test} (z : Zero f inputs) :
    read t (pairing f W (originKey t)) x = (W.contains x && f x) := by
  induction W with
  | nil => simp [pairing,xx,read]
  | cons a W ih =>
    obtain ⟨off,nd⟩ := List.nodup_cons.mp n
    change read t ((if f a then originKey t a else 0) ^^^ pairing f W (originKey t)) x = _
    rw [readAdd,ih nd]
    have zero : read t 0 x = false := by simp [read]
    by_cases fa : f a = true
    · rw [if_pos fa]
      by_cases b : a ∈ core t
      · have i : a ∉ inputs := fun q => Bool.false_ne_true ((z a q).symm.trans fa)
        rw [unitRead t x m a b i]
        by_cases k : x = a
        · subst a
          simp [fa,off]
        rw [beq_eq_false_iff_ne.mpr k];simp [k]
      have d : x ≠ a := fun r => b (r ▸ m)
      rw [away b,zero];simp [d]
    rw [if_neg fa,zero]
    by_cases k : x = a
    · subst a;simp [fa]
    simp [k]

def Reads (t : Bool) (gs : List Gate) (tag : Gate → Mask) :=
  ∀ g ∈ gs, ∃ f, Pulse gs g f ∧ ∀ x ∈ core t, read t (tag g) x = f x

theorem realize (ok : Run t gs) (fr : Fresh gs) (r : Record gs (originKey t) U) :
    ∃ tag, U = gs.map tag ∧ Reads t gs tag := by
  obtain ⟨tag,h⟩ := tagged r (gatesND fr)
  refine ⟨tag,h,?_⟩
  intro g mg
  obtain ⟨f,u⟩ := pulse ok.1 fr g
  have eq := lookup r (gatesND fr) (wiresND fr) (fun _ i => allWires ok.1 i) tag h f u.2
  rw [if_pos mg] at eq
  refine ⟨f,u,?_⟩
  intro x m
  rw [← eq,response (wiresND fr) m u.1,List.contains_iff_mem.mpr (ok.2 m),Bool.true_and]
#print axioms MC.Dual.realize
end MC.Dual
