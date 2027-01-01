import PieceMax
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4600000
set_option maxRecDepth 6500
variable {t : Bool} {S : Tests} {D : Test} {G : Program}

def jointBit (g : Gate) (f : Test) := (f g.1 && f g.2).toNat

theorem doubleBit (g : Gate) (a : Additive D) :
    2*jointBit g D + (D (val g)).toNat = (D g.1).toNat + (D g.2).toNat := by
  rw [jointBit,val,a]
  cases D g.1 <;> cases D g.2 <;> decide

theorem rowSum (g : Gate) (v : ∀ f ∈ S, sound f) :
    2*(S.map (jointBit g)).sum + markedAt S (val g) = markedAt S g.1 + markedAt S g.2 := by
  induction S with
  | nil => rfl
  | cons f S ih =>
    specialize ih (fun _ i => v _ (List.mem_cons_of_mem _ i))
    have b := doubleBit g (v _ List.mem_cons_self).1
    rw [List.map_cons,List.sum_cons,addMark,addMark,addMark];omega

theorem costCons (g : Gate) (G : Program) (D : Test) :
    cost (g::G) D = jointBit g D + cost G D := by
  unfold cost jointBit
  rw [List.filter_cons]
  cases e : D g.1 && D g.2 <;> simp [Nat.add_comm]

theorem costSum (w : wellFormed G) (v : Colors G D S) (a : Additive D) :
    (S.map (cost G)).sum = cost G D := by
  have swap (g : Gate) (R : Program) (Z : Tests) :
      (Z.map (cost (g::R))).sum = (Z.map (jointBit g)).sum + (Z.map (cost R)).sum := by
    induction Z with
    | nil => rfl
    | cons f Z ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
        ih,costCons];omega
  have aux (R : Program) (i : R ⊆ G) : (S.map (cost R)).sum = cost R D := by
    induction R with
    | nil =>
      have z (A : Tests) : (A.map (cost [])).sum = 0 := by
        induction A with
        | nil => rfl
        | cons f A ih => rw [List.map_cons,List.sum_cons,ih];rfl
      rw [z];rfl
    | cons g R ih =>
      obtain ⟨m,j⟩ := List.cons_subset.mp i
      have k := allWires w m
      have r := rowSum g v.soundness
      rw [v.cover _ (k (by simp [eqn] : val g ∈ eqn g)),
        v.cover _ (k (by simp [eqn] : g.1 ∈ eqn g)),
        v.cover _ (k (by simp [eqn] : g.2 ∈ eqn g))] at r
      rw [swap,costCons,ih j]
      have := doubleBit g a
      omega
  exact aux _ (List.Subset.refl _)

/-- Gates beyond the minimum needed to join the marked inputs in one class. -/
def extraJoins (G : Program) (f : Test) := cost G f + 1 - (inputs.filter f).length
def residual (G : Program) (S : Tests) := (S.map (extraJoins G)).sum
def tightClasses (G : Program) (S : Tests) := S.filter fun f => extraJoins G f == 0

theorem localSum (v : ∀ f ∈ S, (inputs.filter f).length ≤ cost G f + 1) :
    (S.map fun f => (inputs.filter f).length).sum + residual G S =
      (S.map (cost G)).sum + S.length ∧ S.length ≤ (tightClasses G S).length + residual G S := by
  induction S with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons f S ih =>
    have k := v _ List.mem_cons_self
    specialize ih (fun _ i => v _ (List.mem_cons_of_mem _ i))
    have z : residual G (f::S) = extraJoins G f + residual G S := by simp [residual]
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.length_cons,z]
    have y : extraJoins G f = cost G f + 1 - (inputs.filter f).length := rfl
    unfold tightClasses at *
    rw [List.filter_cons]
    split <;> simp only [beq_iff_eq,List.length_cons] at * <;> omega

theorem localAccount (ok : Run t G) (a : Additive D)
    (v : Colors G D S) (i : ∀ f ∈ S, (inputs.filter f).length ≤ cost G f + 1) :
    (inputs.filter D).length + residual G S = cost G D + S.length ∧
    (inputs.filter D).length ≤ cost G D + (tightClasses G S).length := by
  obtain ⟨h,k⟩ := localSum i
  rw [inputSum v,costSum ok.1 v a] at h
  exact ⟨h,by omega⟩

#print axioms MC.Pieces.localAccount
end MC.Pieces
