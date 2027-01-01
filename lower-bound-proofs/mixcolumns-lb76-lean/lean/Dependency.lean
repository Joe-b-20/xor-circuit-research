import Model

/-! Formal equation independence by perturbation. No rank library needed.
A test may flag any subset of equations. Assign bits to the signals so that
the XOR of the three bits in each gate is its flag. -/
namespace MC.Sharing
abbrev Word := List Mask

def Fresh : List Gate → Prop
  | [] => True
  | g :: gs => val g ∉ wires gs ∧ Fresh gs

def eqn (g : Gate) := [g.1, g.2, val g]

def parity (f : Mask → Bool) (xs : Word) := xs.foldr (fun x acc => f x ^^ acc) false

theorem parity_perm {a b : Word} (p : a.Perm b) (f : Mask → Bool) :
    parity f a = parity f b := by
  unfold parity
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap => simp only [List.foldr_cons, Bool.xor_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem parity_append (f : Mask → Bool) (a b : Word) :
    parity f (a ++ b) = (parity f a ^^ parity f b) := by
  unfold parity
  induction a with
  | nil => simp
  | cons _ _ ih => simp only [List.cons_append, List.foldr_cons, ih, Bool.xor_assoc]

private theorem present {gs : List Gate} (hw : wellFormed gs = true) {g : Gate} (hg : g ∈ gs) :
    g.1 ∈ wires gs ∧ g.2 ∈ wires gs ∧ val g ∈ wires gs := by
  induction gs with
  | nil => simp at hg
  | cons k ks ih =>
    obtain ⟨⟨ha,hb⟩,hw'⟩ := wf_cons.mp hw
    rw [wires_cons]
    rcases List.mem_cons.mp hg with rfl | hm
    · simp [ha,hb]
    · obtain ⟨x,y,z⟩ := ih hw' hm
      simp [x,y,z]

theorem perturb {gs : List Gate} (hw : wellFormed gs = true) (hf : Fresh gs)
    (test : Word → Bool) :
    ∃ f : Mask → Bool, ∀ g ∈ gs, parity f (eqn g) = test (eqn g) := by
  induction gs with
  | nil => exact ⟨fun _ => false, by simp⟩
  | cons k ks ih =>
    obtain ⟨⟨ha,hb⟩,hw'⟩ := wf_cons.mp hw
    obtain ⟨hn,hf'⟩ := hf
    obtain ⟨f,hf⟩ := ih hw' hf'
    let t := f k.1 ^^ (f k.2 ^^ test (eqn k))
    let F := fun x => if x = val k then t else f x
    have old (x) (hx : x ∈ wires ks) : F x = f x := by
      exact if_neg (fun (e : x = val k) => hn (e ▸ hx))
    refine ⟨F, ?_⟩
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hm
    · have ne : F (val g) = t := if_pos rfl
      simp only [parity,eqn,List.foldr_cons,List.foldr_nil,Bool.xor_false,
        old _ ha,old _ hb,ne]
      unfold t
      generalize f g.1 = a
      generalize f g.2 = b
      cases a <;> cases b <;> simp [eqn]
    · obtain ⟨x,y,z⟩ := present hw' hm
      simpa only [parity,eqn,List.foldr_cons,List.foldr_nil,old _ x,old _ y,old _ z]
        using hf g hm

/-- A repeated mask can be deleted without losing any reachable value. -/
theorem prune {gs : List Gate} (hw : wellFormed gs = true) :
    ∃ ts, wellFormed ts = true ∧ Fresh ts ∧ ts.length ≤ gs.length ∧
      ∀ x, x ∈ wires ts ↔ x ∈ wires gs := by
  induction gs with
  | nil => exact ⟨[],rfl,trivial,Nat.le_refl _,fun _ => Iff.rfl⟩
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,hw'⟩ := wf_cons.mp hw
    obtain ⟨ts,wt,ft,lt,mt⟩ := ih hw'
    by_cases m : val g ∈ wires ts
    · refine ⟨ts,wt,ft,by simp; omega,?_⟩
      intro x
      rw [wires_cons,List.mem_cons,← mt]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    · refine ⟨g :: ts,wf_cons.mpr ⟨⟨(mt _).mpr ha,(mt _).mpr hb⟩,wt⟩,
        ⟨m,ft⟩,by simpa using lt,?_⟩
      intro x
      simp only [wires_cons,List.mem_cons,mt]

theorem prune_computes {gs : List Gate} (hc : Computes gs) :
    ∃ ts, Computes ts ∧ Fresh ts ∧ ts.length ≤ gs.length := by
  obtain ⟨ts,wt,ft,lt,mt⟩ := prune hc.1
  exact ⟨ts,⟨wt,fun o ho => (mt _).mpr (hc.2 o ho)⟩,ft,lt⟩

end MC.Sharing
