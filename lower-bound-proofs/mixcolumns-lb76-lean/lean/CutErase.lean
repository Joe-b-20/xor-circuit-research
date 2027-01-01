import CutTotal
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000
variable {F T : List Gate} {W U : Word} {tag : Gate → Mask} {d : Reverse.Vector}
variable {j : Nat} {f : Test}

def onSite (j : Nat) (x : Mask) := nib j x != 0

theorem silent (r : Record F d U) (eq : U = F.map tag) (nd : W.Nodup)
    (sub : ∀ g ∈ F, eqn g ⊆ W) (h : ∀ g ∈ F, onSite j (tag g) → parity f (eqn g) = false) :
    nib j (pairing f W d) = 0 := by
  induction r with
  | nil => rw [emptyPair];exact nib0 _
  | @step G a L g y recd ih =>
    obtain ⟨e,t⟩ := List.cons.inj eq
    have z := ih t (fun _ i => sub _ (List.mem_cons_of_mem _ i))
      (fun _ i => h _ (List.mem_cons_of_mem _ i))
    rw [linear,atGate f nd (sub g List.mem_cons_self),nibXor,z,show ∀ a : Nib, a ^^^ 0 = a by decide,e]
    split
    next v =>
      apply Classical.byContradiction;intro m
      have b := h _ List.mem_cons_self (bne_iff_ne.mpr m)
      exact Bool.false_ne_true (b.symm.trans v)
    exact nib0 _

def indexes (j : Nat) := [j,j+8,j+16,j+24]
theorem named : ∀ j ∈ positions, primary (col j) = (indexes j).map row ∧
    ∀ k ∈ indexes j, row k ∈ core false ∧ row k ∉ inputs ∧
      (cachedRows false).idxOf (row k) = k := by native_decide
theorem bitZero {x : Mask} (m : nib j x = 0) {k : Nat} (u : k ∈ indexes j) :
    x.getLsbD k = false := by
  simp only [indexes,List.mem_cons,List.not_mem_nil,or_false] at u
  unfold nib at m
  rcases u with rfl|rfl|rfl|rfl <;> bv_decide

/-- A simultaneous change of many equations is invisible on this output
group if every changed equation has zero response there. -/
theorem agreement (p : Duality false F T U) (eq : U = F.map tag)
    (s : j ∈ positions) (z : Zero f inputs)
    (q : ∀ g ∈ F, onSite j (tag g) → parity f (eqn g) = false) :
    Zero f (primary (col j)) := by
  have a := silent p.recd eq (wiresND p.fr) (fun _ m => allWires p.ok.1 m) q
  obtain ⟨e,u⟩ := named j s
  rw [e]
  intro x m
  obtain ⟨k,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,c,o⟩ := u k v
  have r := response (wiresND p.fr) b z
  unfold MC.Dual.read at r
  rw [if_neg c,o,bitZero a v,List.contains_iff_mem.mpr (p.ok.2 b),Bool.true_and] at r
  exact r.symm

def gatesOK (j : Nat) (tag : Gate → Mask) (F : List Gate) (a : Mask → Mask) :=
  ∀ g ∈ F, onSite j (tag g) → a (val g) = a g.1 ^^^ a g.2

theorem unchanged (p : Duality false F T U) (eq : U = F.map tag)
    (s : j ∈ positions) {a : Mask → Mask} (z : ∀ x ∈ inputs, a x = x)
    (q : gatesOK j tag F a) : ∀ x ∈ primary (col j), a x = x := by
  intro x m
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  let f : Test := fun y => (a y).getLsbD i ^^ y.getLsbD i
  have h : Zero f inputs := fun y u => by simp [f,z y u]
  have w : ∀ g ∈ F, onSite j (tag g) → parity f (eqn g) = false := by
    intro g r b
    simp only [parity,eqn,List.foldr_cons,List.foldr_nil,f,q g r b]
    unfold val;bv_decide
  have d := agreement p eq s h w x m
  unfold f at d;bv_decide
#print axioms MC.Cut.unchanged
end MC.Cut
