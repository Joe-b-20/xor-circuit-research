import JointRate
import PairResult
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

def adj (w t : Nat) (k : Kind) (l : Dict) := if t=w then newL k l else L k l

def newAt (w : Nat) (I : Word) (j : Nat) :=
  adj w j (if dropHigh j then Kind.first else diag) (book j I) +
  adj w (prev j) (if freePos (prev j) then Kind.start else step) (book (prev j) I)

def added (w j : Nat) := if prev j=w then 1 else 0
def targetAt (w j : Nat) := billAt j + added w j
theorem gross (s : w ∈ positions) : (positions.map (targetAt w)).sum = 116 :=
  (show ∀ k ∈ positions, (positions.map (targetAt k)).sum = 116 by native_decide) _ s
theorem feesNew (hw : dropHigh w) (I : Word) : (positions.map (newAt w I)).sum ≤ MC.Cut.total I := by
  let a i := adj w i (if dropHigh i then Kind.first else diag) (book i I)
  let b i := adj w i (if freePos i then start else step) (book i I)
  have e : (positions.map (newAt w I)).sum = (positions.map fun i => a i + b i).sum := rotate a b
  rw [e,MC.Cut.total]
  generalize positions = s
  induction s with
  | nil => simp
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    obtain ⟨_,_,u,_,_,_,v,ww,_⟩ := budgets (book i I)
    unfold a b MC.Cut.bill
    by_cases e : i=w
    · subst i
      have y : ¬freePos w := by
        have a : w=1 ∨ w=4 := by simpa [dropHigh] using hw
        rcases a with rfl|rfl <;> decide
      simp only [adj,if_pos hw,if_neg y,if_true]
      exact shared _
    simp only [adj,if_neg e]
    split <;> split <;> omega


theorem improved (s : t ∈ positions) (d : (primary B).Nodup)
    (p : ∀ x ∈ primary B, Pure x) {l r : Dict} (c : cover l r (tile t j B))
    (k : Kind) (m : mat (tile t j B) = add u v (target k)) (h : MC.Cut.inside u l)
    (cond : t=w → ev u) (kind : k=Kind.first ∨ k=step) :
    due k + (if t=w ∧ k=step then 1 else 0) ≤
    (tile t j B).length + adj w t k l + R k r + off k u := by
  by_cases o : t=w
  · have a := cond o
    have b : u ≠ 0 := fun eq => by rw [eq] at a; contradiction
    have up : Up (newFee k u) := by
      intro i j x y m n
      obtain ⟨f,g⟩ := orderly (flag u ||| i) (flag u ||| x) (by bv_decide)
      obtain ⟨_,d,_,e,_⟩ := monotone j y n
      rcases kind with rfl|rfl
      · exact Nat.add_le_add f d
      exact Nat.add_le_add g e
    have pay (x) (pr : certified (newFee k u) x (add u v (target k))) :
        x ≤ (tile t j B).length + (newL k l + R k r) := by
      have z := sound pr up m (MC.Cut.nonzero _ _ _) (MC.Cut.distinct s d p) c
      unfold newFee at z;rw [show flag u ||| l = l from h] at z;exact z
    rcases kind with rfl|rfl
    · have y := pay 7 (firstPass _ a _)
      rw [off,if_neg b];simp [due,adj,o,a] at y ⊢;omega
    have y := pay 3 (stepPass _ a _)
    rw [off,if_neg b];simp [due,adj,o,a] at y ⊢;omega
  simpa [o,adj] using lower s d p c k m h

end
end MC.Cut.Strip.RankEdit.Pair
