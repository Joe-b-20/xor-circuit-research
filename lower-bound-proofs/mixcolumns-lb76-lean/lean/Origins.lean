import Collect
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000

abbrev Vector := Mask → Mask
def addV (s t : Vector) : Vector := fun x => s x ^^^ t x
infixl:65 " ⊕ₘ " => addV
def blank : Vector := fun _ => 0
def unitV (x r : Mask) : Vector := fun w => if x = w then r else 0
def bump (g : Gate) (r : Mask) := unitV (val g) r ⊕ₘ unitV g.1 r ⊕ₘ unitV g.2 r
def vector (A : Board) : Vector :=
  A.foldr (fun p a => unitV p.1 p.2 ⊕ₘ a) blank
def flip (A : Board) := A.map Prod.swap

@[simp] theorem cancelV (a b c : Vector) : a ⊕ₘ b ⊕ₘ (b ⊕ₘ c) = a ⊕ₘ c := by
  funext x;simp [addV,← BitVec.xor_assoc,BitVec.xor_assoc (a x) (b x) (b x)]
@[simp] theorem selfV (a : Vector) : a ⊕ₘ a = blank := by funext x;simp [blank,addV]
theorem symV (a b : Vector) : a ⊕ₘ b = b ⊕ₘ a := by funext x;exact BitVec.xor_comm _ _
theorem assocV (a b c : Vector) : a ⊕ₘ b ⊕ₘ c = a ⊕ₘ (b ⊕ₘ c) := by funext x;exact BitVec.xor_assoc _ _ _
theorem vecCons (a b : Mask) (A : Board) : vector ((a,b)::A) = unitV a b ⊕ₘ vector A := rfl
theorem leftV (a b c : Mask) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc,BitVec.xor_comm a b,BitVec.xor_assoc]
theorem vecPerm {A B : Board} (p : A.Perm B) : vector A = vector B := by
  induction p with
  | nil => rfl
  | cons x _ ih => cases x;rw [vecCons,vecCons,ih]
  | swap x y L => cases x;cases y;funext i;exact leftV _ _ _
  | trans _ _ ih jh => exact ih.trans jh

/-- The list records a complete reverse mask at every gate. -/
inductive Record : List Gate → Vector → Word → Prop where
  | nil : Record [] blank []
  | step {gs f us} (g : Gate) (r : Mask) : Record gs f us →
      Record (g::gs) (bump g r ⊕ₘ f) (r::us)
variable {A B C : Board} {gs ds ks ls : List Gate} {f h : Vector} {us vs : Word}

theorem Record.add (a : Record gs f us) (b : Record ds h vs) :
    Record (gs++ds) (f ⊕ₘ h) (us++vs) := by
  induction a with
  | nil =>
    rw [show blank ⊕ₘ h = h by funext i;simp [blank,addV]]
    exact b
  | step g r _ ih =>
    rw [List.cons_append,List.cons_append,assocV]
    exact .step _ _ ih

theorem Record.outside (a : Record gs f us) (wf : wellFormed gs) {x : Mask} (m : x ∉ wires gs) :
    f x = 0 := by
  induction a with
  | nil => rfl
  | step g r _ ih =>
    obtain ⟨⟨a,b⟩,u⟩ := wf_cons.mp wf
    rw [wires_cons,List.mem_cons,not_or] at m
    have l : g.1 ≠ x := fun e => m.2 (e ▸ a)
    have r : g.2 ≠ x := fun e => m.2 (e ▸ b)
    simp [bump,unitV,addV,ih u m.2,l,r,Ne.symm m.1]

theorem Record.unique (a : Record gs f us) (b : Record gs f vs)
    (wf : wellFormed gs) (fr : Fresh gs) : us = vs := by
  suffices ∀ d v, Record gs d v → f = d → us = v from this _ _ b rfl
  clear b
  induction a with
  | nil => intro d v r _;cases r;rfl
  | @step L d u g w bill ih =>
    intro _ _ b e
    obtain ⟨m,fr⟩ := fr
    obtain ⟨⟨a,c⟩,wf⟩ := wf_cons.mp wf
    cases b with
    | @step _ k v _ w' bill' =>
      have l : g.1 ≠ val g := fun e => m (e ▸ a)
      have r : g.2 ≠ val g := fun e => m (e ▸ c)
      have wq := congrFun e (val g)
      simp [addV,bump,unitV,l,r,bill.outside wf m,bill'.outside wf m] at wq
      subst w'
      have dk : d = k := by funext x;exact (BitVec.xor_right_inj _).mp (congrFun e x)
      rw [ih wf fr k v bill' dk]

def prim (A : Board) := A.map Prod.fst
def uses (gs : List Gate) := gs.flatMap fun g => [g.1,g.2]
def massO (L : Word) : Int := k L
theorem mass_cons (a : Mask) (L : Word) : massO (a::L) = (bit a : Int) + massO L := by
  simp [massO,k_cons]
theorem mass_append (L R : Word) : massO (L++R) = massO L + massO R := by
  induction L with
  | nil => simp [massO,k]
  | cons x L ih => rw [List.cons_append,mass_cons,mass_cons,ih,Int.add_assoc]
theorem mass_perm {L R : Word} (a : L.Perm R) : massO L = massO R :=
  congrArg Int.ofNat (perm_sum (a.map bit))

/-- Count every wire and every odd contribution on both sides of a
partial reversal. The odd outputs will be tracked separately. -/
structure Flow (A B : Board) (gs ds : List Gate) (U V : Word) : Prop where
  front : Record gs (vector A ⊕ₘ vector B) U
  back : Record ds (vector (flip A) ⊕ₘ vector (flip B)) V
  countL : ∀ x, (prim A).count x + (uses gs).count x =
    (prim B).count x + (gs.map val).count x + V.count x
  countR : ∀ x, (side B).count x + (uses ds).count x =
    (side A).count x + (ds.map val).count x + U.count x
  oddL : massO (prim A) + 2*X gs = massO (prim B) + massO V
  oddR : massO (side B) + 2*X ds = massO (side A) + massO U

theorem Flow.next {U V W Z : Word} (p : Flow A B gs ds U V) (q : Flow B C ks ls W Z) :
    Flow A C (gs++ks) (ls++ds) (U++W) (Z++V) := by
  constructor
  · simpa only [cancelV] using p.front.add q.front
  · have e : vector (flip B) ⊕ₘ vector (flip C) ⊕ₘ (vector (flip A) ⊕ₘ vector (flip B)) =
        vector (flip A) ⊕ₘ vector (flip C) := by rw [symV (vector (flip B) ⊕ₘ _),cancelV]
    simpa only [e] using q.back.add p.back
  · intro x
    have i := p.countL x;have j := q.countL x
    simp only [uses,List.flatMap_append,List.map_append,List.count_append] at *
    omega
  · intro x
    have i := p.countR x;have j := q.countR x
    simp only [uses,List.flatMap_append,List.map_append,List.count_append] at *
    omega
  · rw [X_append,mass_append];have := p.oddL;have := q.oddL;omega
  · rw [X_append,mass_append];have := p.oddR;have := q.oddR;omega

theorem Flow.perm (p : A.Perm B) : Flow A B [] [] [] [] := by
  have a : (prim A).Perm (prim B) := p.map _
  have b : (side A).Perm (side B) := p.map _
  constructor
  · rw [vecPerm p,selfV];exact .nil
  · rw [vecPerm (show (flip A).Perm (flip B) from p.map _),selfV];exact .nil
  · intro x;simp [a.count_eq x,uses]
  · intro x;simp [b.count_eq x,uses]
  · rw [mass_perm a];simp [X,massO,k]
  · rw [mass_perm b];simp [X,massO,k]

theorem Flow.before (p : Flow B C gs ds us vs) (q : A.Perm B) : Flow A C gs ds us vs := by
  simpa using (Flow.perm q).next p
end MC.Reverse
