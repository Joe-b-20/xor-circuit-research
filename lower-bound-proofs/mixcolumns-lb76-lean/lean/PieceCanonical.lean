import PieceInterface
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 3900000
set_option maxRecDepth 7200
variable {S : Tests} {D E f : Test} {G : Program} {t : Bool} {x y : Mask}

def supported (G : Program) (D E : Test) :=
  Additive E ∧ ∀ x ∈ wires G, D x = false → E x = false

theorem oneClass (c : Colors G D S) (m : f ∈ S) : supported G D f := by
  refine ⟨(c.soundness _ m).1,?_⟩
  intro z i v
  apply Bool.eq_false_iff.mpr
  intro g
  have q := c.cover z i
  rw [v,Bool.toNat_false] at q
  have r : 0 < markedAt S z :=
    List.length_pos_of_mem (List.mem_filter.mpr ⟨m,g⟩)
  omega

theorem fitInputs (A : Test) :
    ∃ H, Additive H ∧ ∀ z ∈ inputs, H z = A z := by
  let L := inputs.filter A
  let b := fun z u : Mask => oddMask (z &&& u)
  refine ⟨fun z => parity (b z) L,?_,?_⟩
  · intro a c
    have aux (U : Word) : parity (b (a ^^^ c)) U = (parity (b a) U ^^ parity (b c) U) := by
      induction U with
      | nil => rfl
      | cons u U ih =>
        have h : b (a ^^^ c) u = (b a u ^^ b c u) := by
          unfold b
          rw [show (a ^^^ c) &&& u = (a &&& u) ^^^ (c &&& u) by bv_decide,odd_additive]
        simp only [parity,List.foldr_cons,h] at ih ⊢;rw [ih];bv_decide
    exact aux L
  intro z i
  have l : inputs.Nodup := by native_decide
  have table : inputs.all fun z => inputs.all fun u => b z u == (z == u) := by native_decide
  have e (U : Word) (u : U ⊆ inputs) :
      parity (b z) U = parity (fun y => z == y) U := by
    induction U with
    | nil => rfl
    | cons y Y ih =>
      obtain ⟨m,j⟩ := List.cons_subset.mp u
      have k := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp table _ i) _ m)
      change (b z y ^^ parity (b z) Y) = ((z == y) ^^ parity (fun y => z == y) Y)
      rw [k,ih j]
  change parity (b z) L = _
  rw [e L (fun _ m => (List.mem_filter.mp m).1),evalOne (show L.Nodup from l.filter A)]
  apply Bool.eq_iff_iff.mpr
  simp [L,i]

/-- On the wires, the intersection of two subtests is itself linear. -/
theorem meetWire (w : wellFormed G) (a : Additive D) (u : supported G D f)
    (v : supported G D E) :
    ∃ H, Additive H ∧ ∀ z ∈ wires G, H z = (f z && E z) := by
  obtain ⟨H,l,r⟩ := fitInputs (fun z => f z && E z)
  refine ⟨H,l,?_⟩
  induction G with
  | nil => exact r
  | cons g G ih =>
    obtain ⟨⟨i,j⟩,k⟩ := wf_cons.mp w
    specialize ih k ⟨u.1,fun _ m => u.2 _ (List.mem_cons_of_mem _ m)⟩
      ⟨v.1,fun _ m => v.2 _ (List.mem_cons_of_mem _ m)⟩
    intro z h
    rcases List.mem_cons.mp h with rfl|h
    · have both (x : Mask) (m : x ∈ wires (g::G)) :
          D x = false → f x = false ∧ E x = false := fun s => ⟨u.2 _ m s,v.2 _ m s⟩
      have m := both _ (List.mem_cons_of_mem _ i)
      have n := both _ (List.mem_cons_of_mem _ j)
      have p := both _ List.mem_cons_self
      rw [val,a,u.1,v.1] at p
      rw [val,l,ih _ i,ih _ j,u.1,v.1];bv_decide
    exact ih z h

/-- Tests that vanish off D cannot separate any two wires in a finest class. -/
theorem indivisible (ok : Run t G) (a : Additive D) (c : Decomposition t G D S)
    (m : f ∈ S) (u : supported G D E)
    (i : x ∈ wires G) (j : y ∈ wires G) (b : f x = true) (d : f y = true) :
    E x = E y := by
  apply Classical.byContradiction
  intro diff
  obtain ⟨H,l,r⟩ := meetWire ok.1 a (oneClass c.colors m) u
  let K := fun z => f z ^^ H z
  have e : Additive K := by
    intro v w;unfold K;rw [(c.colors.soundness _ m).1,l];bv_decide
  have hx := r _ i
  have hy := r _ j
  rw [b,Bool.true_and] at hx
  rw [d,Bool.true_and] at hy
  have s : sound H ∧ sound K := by
    unfold sound
    cases p : E x <;> cases q : E y <;> simp only [p,q] at hx hy diff
    · contradiction
    · exact ⟨⟨l,y,hy⟩,e,x,by simp [K,b,hx]⟩
    · exact ⟨⟨l,x,hx⟩,e,y,by simp [K,d,hy]⟩
    contradiction
  have p : Colors G f [H,K] := by
    constructor
    · simpa using s
    · intro z h
      rw [addMark,addMark,r z h]
      unfold K
      rw [r z h]
      cases f z <;> cases E z <;> rfl
    have := c.localCost _ m
    simp only [List.length_cons,List.length_nil];omega
  obtain ⟨A,B,z⟩ := List.mem_iff_append.mp m
  have w := c.colors
  rw [z] at w
  have q := c.maximum _ (replaceOne w p (by simp))
  rw [z] at q
  simp only [List.length_append,List.length_cons,List.length_nil] at q;omega

/-- This equivalence determines the class relation from the circuit alone. -/
theorem sameClass (ok : Run t G) (a : Additive D) (c : Decomposition t G D S)
    (i : x ∈ wires G) (j : y ∈ wires G) (b : D x = true) :
    (∃ f ∈ S, f x = true ∧ f y = true) ↔ ∀ E, supported G D E → E x = E y := by
  constructor
  · rintro ⟨f,m,l,h⟩ E u
    exact indivisible ok a c m u i j l h
  intro k
  have u := c.colors.cover x i
  rw [b,Bool.toNat_true] at u
  have h : 0 < markedAt S x := by omega
  obtain ⟨f,v⟩ := List.exists_mem_of_length_pos h
  obtain ⟨m,l⟩ := List.mem_filter.mp v
  exact ⟨f,m,l,(k _ (oneClass c.colors m)).symm.trans l⟩

theorem sameOdd (ok : Run t G) (c : Interface t G S)
    (i : x ∈ wires G) (j : y ∈ wires G) (b : oddMask x = true) :
    (∃ f ∈ S, f x = true ∧ f y = true) ↔
    ∀ E, Additive E → (∀ z ∈ wires G, oddMask z = false → E z = false) → E x = E y := by
  rw [sameClass ok odd_additive c.split i j b]
  exact ⟨fun k E r s => k E ⟨r,s⟩,fun k E r => k E r.1 r.2⟩

#print axioms MC.Pieces.indivisible
#print axioms MC.Pieces.sameClass
#print axioms MC.Pieces.sameOdd
end MC.Pieces
