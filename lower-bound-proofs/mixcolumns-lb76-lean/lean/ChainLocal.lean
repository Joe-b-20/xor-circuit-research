import TwoChain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

/-- For any bit outside the window, toggling a port's value on this bit
    annihilates the port. A second source must obstruct the substitution. -/
theorem toggleBlocker (p : Minimum F) (w : Window B M) (a : port F B x)
    (t : Nat) (mt : M.getLsbD t = false) (xt : x.getLsbD t = true) :
    ∃ y, port F B y ∧ y.getLsbD t = true ∧ y ^^^ x ∉ free F B := by
  let f := fun z : Mask => if z.getLsbD t then z ^^^ x else z
  apply Classical.byContradiction;intro empty
  have on (z) (v : port F B z) : f z ∈ free F B := by
    by_cases d : z.getLsbD t
    · rw [show f z = z ^^^ x by simp [f,d]]
      exact Classical.byContradiction (fun u => empty ⟨z,v,d,u⟩)
    simpa [f,d] using v.1
  have fix (z) (v : target B z) : f z = z := by
    have h := congrArg (fun y : Mask => y.getLsbD t) (w.outputs z v)
    simp [mt] at h
    simp [f,h]
  have lin (j : Gate) (_ : j ∈ remnant F B) : f (val j) = f j.1 ^^^ f j.2 := by
    unfold f val
    rw [BitVec.getLsbD_xor]
    cases j.1.getLsbD t <;> cases j.2.getLsbD t <;> simp <;> bv_decide
  exact survive p B f on fix lin a (by simp [f,xt])

theorem missingBit (bad : x &&& M ≠ x) :
    ∃ t, M.getLsbD t = false ∧ x.getLsbD t = true := by
  apply Classical.byContradiction;intro no
  apply bad
  apply BitVec.eq_of_getLsbD_eq
  intro t _
  rw [BitVec.getLsbD_and]
  have h : ¬(M.getLsbD t = false ∧ x.getLsbD t = true) := fun e => no ⟨t,e⟩
  revert h
  cases M.getLsbD t <;> cases x.getLsbD t <;> decide

/-- In a cut comprising one two-gate chain, the XOR of its crossing
    values is a stage operand. They cannot obstruct each other's toggles. -/
theorem chainLocal (p : Least F) (b : bridges F B ≤ 2) (w : Window B M)
    (m : g ∈ F) (c : across F whole B g) (n : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F))
    (no : ∀ y, port F B y → y ∈ 0 :: stage F → y &&& M = y) :
    ∀ y, port F B y → y &&& M = y := by
  obtain ⟨h,_,_,_,_,_,⟨s,d,u⟩,cover⟩ := chainTwo p b m c n
  have v : val g ^^^ val h = s := by
    unfold val at *
    rcases u with u|u <;> bv_decide
  intro y a
  apply Classical.byContradiction;intro bad
  obtain ⟨t,mt,yt⟩ := missingBit bad
  obtain ⟨z,dz,zt,k⟩ := toggleBlocker ⟨p.valid.ok,p.shortest⟩ w a t mt yt
  have pair (q) (i : port F B q) (o : (q : Mask).getLsbD t = true) : q = val g ∨ q = val h := by
    have r : q ∉ 0 :: stage F := by
      intro l
      have e := congrArg (fun x : Mask => x.getLsbD t) (no q i l)
      simp [mt,o] at e
    obtain ⟨j,e,f,u⟩ := sharedSource p B q i.1 i.2 r
    rw [←f]
    rcases cover j e u with rfl|rfl <;> simp
  have zero : (0:Mask) ∈ free F B := by simp [free]
  have freeS : s ∈ free F B := (outsideOK p.valid B).2.1 (List.mem_cons_of_mem _ d)
  apply k
  rcases pair z dz zt with j|j <;> rcases pair y a yt with l|l <;> rw [j,l]
  · simpa using zero
  · rw [v];exact freeS
  · rw [BitVec.xor_comm,v];exact freeS
  simpa using zero

theorem chainTopLocal (p : Least F) (b : bridges F B ≤ 2) (w : Window B M)
    (m : g ∈ F) (c : across F whole B g) (n : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F))
    (no : ∀ y, port F B y → y ∈ 0 :: stage F → y &&& M = y) :
    val g &&& M = val g := by
  obtain ⟨h,t,_,_,_,_,⟨_,_,v⟩,cover⟩ := chainTwo p b m c n
  have child : Flow.Child h g := v.elim (fun a => .inl a.1.symm) (fun a => .inr a.1.symm)
  have top (j) (u : j ∈ F) (k : across F whole B j) : val g ≠ j.1 ∧ val g ≠ j.2 := by
    have e : ¬Flow.Child g j := by
      rcases cover j u k with rfl|rfl
      · exact Flow.irreflexive p.valid m
      exact Flow.noCycle p.valid t m child
    exact ⟨fun r => e (.inl r),fun r => e (.inr r)⟩
  exact (topOfCut p m c top).elim (chainLocal p b w m c n no _) (w.outputs _)
#print axioms chainTopLocal
#print axioms toggleBlocker
#print axioms chainLocal
end
end MC.Cut.Strip.Fold.Triad.Core
