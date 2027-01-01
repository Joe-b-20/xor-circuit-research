import StripTransfer
import StripAll
namespace MC.Cut.Strip.Back
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind Edge
set_option maxHeartbeats 3300000
set_option maxRecDepth 7200
variable {j : Nat} {I : Word} {Q : List Gate}

def feeExtra (j : Nat) := if extra j then 3 else 0
theorem getExtra (e : feeExtra j = 3) : extra j := by unfold feeExtra at e;split at e <;> first | assumption | contradiction

def Full (W : Nat → Dict) (j q : Nat) :=
  ∃ r, Nonempty (Data (W j) (W (prev j)) (W 7) r q (feeExtra j))

theorem pack (h : j ∈ positions) (pure : ∀ x ∈ I, Pure x)
    (wf : containsAll I Q) (out : primary (col j) ⊆ Q.map val ++ I)
    {q : Nat} (bound : Q.length ≤ q) : Full (fun i => book i I) j q := by
  obtain ⟨B,D,f,d,n⟩ := factor wf out
  rw [show (col j).length = 4 from rfl] at n
  have p := fun x u => pure x (f.src u)
  let r := book j (D.map val ++ side (col j))
  have cv (i : Nat) : cover (book i I) r (tile i j B) := by
    intro t u
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i j B) = view i j (col j) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  obtain ⟨a,b,c,z,_,s⟩ := facts j h
  have u := (eq j).trans a
  have v := (eq (prev j)).trans b
  have da := distinct (j:=j) h d p
  have db := distinct (j:=j) (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) d p
  let C := if extra j then (tile 7 j B).length else 0
  have size : (tile j j B).length + (tile (prev j) j B).length + C + cost r ≤ q+4 := by
    have l := charges f.run j
    rw [z,Nat.add_zero] at l
    change cost r ≤ D.length at l
    have y := sparse h p
    unfold uses lanes at y
    unfold C
    split <;> rename_i w <;>
      simp only [w,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y <;> omega
  have hi : 7 ∈ positions := by decide
  have n0 := sound (verified diag) (growing diag) u (nonzero _ _ _) da (cv j)
  have n1 := sound (verified step) (growing step) v (nonzero _ _ _) db (cv _)
  have n2 := sound (reverseChecks endA) (upEdge endA) u (nonzero _ _ _) da (cv _)
  have n3 := sound (reverseChecks endB) (upEdge endB) v (nonzero _ _ _) db (cv _)
  have n4 := sound (reverseChecks nearA) (upEdge nearA) u (nonzero _ _ _) da (cv _)
  have n5 := sound (reverseChecks innerB) (upEdge innerB) v (nonzero _ _ _) db (cv _)
  have n6 := stronger (b:=false) u (nonzero _ _ _) da (cv _)
  have n7 := stronger (b:=true) v (nonzero _ _ _) db (cv _)
  simp only [price,due] at n0 n1
  simp only [basePrice,goal] at n2 n3 n4 n5
  simp only [threshold] at n6 n7
  refine ⟨r,⟨⟨(tile j j B).length,(tile (prev j) j B).length,C,size,n0,n1,?_,n2,n3,n4,n5,n6,n7,?_,?_⟩⟩⟩
  · unfold feeExtra C;split
    next e =>
      exact sound testHub (fun _ _ _ _ _ _ => Nat.le_refl _) ((eq 7).trans (c e))
        (nonzero _ _ _) (distinct hi d p) (cv 7)
    exact Nat.le_refl _
  · intro e
    have y := getExtra e
    rw [show C = _ from if_pos y]
    exact extraBound ((eq 7).trans (c y)) (nonzero _ _ _) (distinct hi d p) (cv _)
  intro e x y
  have m := getExtra e
  have t := sound (fourMore _ x _ y) (limitUp _ _) ((eq 7).trans (c m))
    (nonzero _ _ _) (distinct hi d p) (cv 7)
  simp [limit] at t
  simpa [C,m] using t
end MC.Cut.Strip.Back
