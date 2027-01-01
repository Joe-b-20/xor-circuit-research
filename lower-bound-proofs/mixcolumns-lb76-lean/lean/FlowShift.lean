import FlowJoin
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region} {A : Mask}

/-- Replace a chosen outside coordinate by an arbitrary free stage value.
All other outside coordinates are projected away. -/
def shift (t : Nat) (A : Mask) (i : Nat) (x : Mask) :=
  seeAt i x ^^^ if (rest i x).getLsbD t then A else 0

def Safe (F : List Gate) (D : Region) (t : Nat) (A : Mask) :=
  ∀ i ∈ positions, D (block i) → dropHigh i → ∀ x ∈ box (stage F) i F,
    usedAt F i x → x ∉ stage F → (rest i x).getLsbD t → A &&& stripe i = 0

theorem shiftXor (t : Nat) (A : Mask) (i : Nat) (g : Gate) :
    shift t A i (val g) = shift t A i g.1 ^^^ shift t A i g.2 := by
  have l : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
  have r : rest i (val g) = rest i g.1 ^^^ rest i g.2 := restXor i _ _
  unfold shift
  rw [l,r,BitVec.getLsbD_xor]
  cases (rest i g.1).getLsbD t <;> cases (rest i g.2).getLsbD t <;> simp <;> bv_decide

theorem shiftLegal (p : Valid F) (m : A ∈ (0:Mask)::stage F) (v : Safe F D t A) :
    Legal F D (shift t A) := by
  refine ⟨?_,?_,?_,fun g _ i _ _ _ _ _ => shiftXor t A i g⟩
  · intro i s _ x n
    by_cases a : seeAt i x = 0
    · rw [shift,a]
      split
      · simpa using m
      simp
    have e := Lens.intact s ((stageInfo p.fr).2.2.1 _ n) a
    simpa [shift,rest,e] using (List.mem_cons_of_mem (0:Mask) n)
  · intro i s _ x n;simp [shift,rest,dest s n]
  intro i s o d x u b n
  have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
  obtain ⟨e,c⟩ := sameView d (by rw [(freeAt a).2.1];exact boxOut d u n)
  have w : shift t A i x = shift t A (i-1) x := by simp only [shift,rest,e]
  refine ⟨w,?_⟩
  rw [shift];split
  next z => have := v _ s o d _ u b n z;bv_decide
  simpa using c

theorem shiftPrice (p : Valid F) (m : A ∈ (0:Mask)::stage F) (v : Safe F whole t A) :
    88 + Lens.saving F (active F (shift t A)) ≤ routedCost F :=
  price p (shiftLegal p m v)

def Rejects (F : List Gate) (D : Region) (f : Ink) (i : Nat) (g : Gate) :=
  D (block i) ∧ g ∈ F ∧ i ∈ usesAt F g ∧ ¬active F f i g

theorem noTriple (b : Tight F D) {f : Ink} (p : Legal F D f)
    (u : Rejects F D f i h) (v : Rejects F D f j k) (e : h ≠ k)
    (w : Rejects F D f r g) : (r,g) = (i,h) ∨ (r,g) = (j,k) := by
  have c (i h) (y : Rejects F D f i h) : ¬fee F D f i h := by
    rw [fee,if_pos y.1];exact y.2.2.2
  exact twoOnly (P:=fee F D f) (b f p)
    u.2.1 u.2.2.1 (c _ _ u) v.2.1 v.2.2.1 (c _ _ v) e w.2.1 w.2.2.1 (c _ _ w)

/-- At a saving limit of two, every safe shift that kills a wire
forces all of its zero-valued uses to occupy a single other slot. -/
theorem uniqueConsumer (b : Tight F D) {f : Ink} (p : Legal F D f)
    (o : D (block i)) (m : h ∈ F) (s : i ∈ usesAt F h) (z : f i (val h) = 0)
    (a : D (block j)) (n : k ∈ F) (u : j ∈ usesAt F k) (d : h ≠ k)
    (w : Child h k) (y : f j (val h) = 0)
    (c : D (block r)) (l : g ∈ F) (v : r ∈ usesAt F g) (e : h ≠ g)
    (q : Child h g) (x : f r (val h) = 0) : (r,g) = (j,k) := by
  have aux (g r) (l : Child h g) (a : f r (val h) = 0) : ¬active F f r g := by
    rcases l with l|l <;> rw [l] at a <;> simp [active,tax,a]
  exact (noTriple b p ⟨o,m,s,by simp [active,tax,z]⟩ ⟨a,n,u,aux _ _ w y⟩ d
    ⟨c,l,v,aux _ _ q x⟩).resolve_left (fun a => e (congrArg Prod.snd a.symm))

end
end MC.Cut.Strip.Flow
