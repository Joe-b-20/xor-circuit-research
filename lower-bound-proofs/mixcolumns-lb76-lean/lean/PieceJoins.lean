import PieceDirect
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4600000
set_option maxRecDepth 6100
variable {t : Bool} {D : Test} {G : Program} {R : Family}

theorem sixEach (f : Free t R) : 6*R.length ≤ R.flatten.length := by
  induction R with
  | nil => exact Nat.le_refl _
  | cons W R ih =>
    obtain ⟨n,s,_,v⟩ := f.head
    obtain ⟨z,l⟩ := f.good W List.mem_cons_self
    have d := shortest n s z
    specialize ih v
    rw [List.length_cons,List.flatten_cons,List.length_append]; omega

theorem little {W : Word} (f : Free t R) (q : R.flatten.Perm W) (m : Minimal W) :
    R.length ≤ 1 := by
  cases R with
  | nil => decide
  | cons H R =>
    obtain ⟨n,s,_,v⟩ := f.head
    obtain ⟨z,l⟩ := f.good H List.mem_cons_self
    have k := m H n (fun _ i => q.mem_iff.mp (List.mem_append_left _ i)) z l
    have j := q.length_eq
    rw [List.flatten_cons,List.length_append] at j
    have := sixEach v
    rw [List.length_cons];omega

/-- Test both operands before each XOR. Count it if both values test true. -/
theorem joinBounds (t : Bool) (ok : Run t G) (a : Additive D) :
    let m := (inputs.filter D).length
    let W := exposed (!t) D
    m ≤ cost G D + 8 ∧
    (W.length < 64 → m ≤ cost G D + 7) ∧
    6*m ≤ 6*cost G D + W.length ∧
    (Minimal W → m ≤ cost G D + 1) := by
  have o : Run (!(!t)) G := by simpa using ok
  obtain ⟨S,c,f,p,h,l⟩ := direct o a
  have u := c.charge
  have v := sixEach f
  rw [p.length_eq,parts,List.length_map] at v
  dsimp only
  refine ⟨by omega,by omega,by omega,?_⟩
  intro r
  have e := little f p r
  rw [parts,List.length_map] at e;omega

theorem splitOdd (t : Bool) (ok : Run t G) :
    ∃ S, Colors G oddMask S ∧ S.length ≤ 8 ∧
      Free (!t) (parts (!t) S) ∧ (parts (!t) S).flatten.Perm (core (!t)) ∧
      32 ≤ cost G oddMask + S.length ∧
      (cost G oddMask = 24 → S.length = 8) := by
  have o : Run (!(!t)) G := by simpa using ok
  obtain ⟨S,c,f,p,h,_⟩ := direct o odd_additive
  rw [allMarked] at p
  have u := c.charge
  rw [show (inputs.filter oddMask).length = 32 by native_decide] at u
  exact ⟨S,c,h,f,p,u,by omega⟩

theorem oddCost (G : Program) : (cost G oddMask : Int) = X G := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    have v : X (g::G) = oo g + X G := by simp [X]
    rw [v,oo,← ih]
    unfold cost
    rw [List.filter_cons];split <;> simp [Int.add_comm]

theorem bothDirections (t : Bool) (ok : Run t G) : 24 ≤ X G := by
  obtain ⟨_,_,h,_,_,l,_⟩ := splitOdd t ok
  rw [← oddCost];omega

theorem unrestrictedJoin (hc : Computes G) (a : Additive D) :
    (inputs.filter D).length ≤ cost G D + 8 ∧
    ((exposed true D).length < 64 → (inputs.filter D).length ≤ cost G D + 7) ∧
    6*(inputs.filter D).length ≤ 6*cost G D + (exposed true D).length ∧
    (Minimal (exposed true D) → (inputs.filter D).length ≤ cost G D + 1) :=
  joinBounds false (asRun hc) a

#print axioms MC.Pieces.splitOdd
#print axioms MC.Pieces.bothDirections
#print axioms MC.Pieces.unrestrictedJoin
end MC.Pieces
