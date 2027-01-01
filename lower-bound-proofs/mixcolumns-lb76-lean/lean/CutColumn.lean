import CutBook
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

def col (j : Nat) : Board := [ (row j, unit j), (row (j+8),unit (j+8)),
  (row (j+16),unit (j+16)), (row (j+24),unit (j+24)) ]
def prev (j : Nat) := (j+7)%8
def extra (j : Nat) := [1,3,4].contains j
def lanes (j : Nat) := j :: prev j :: (if extra j then [7] else [])
def needed (j : Nat) : Nat := 14 + (if extra j then 3 else 0)
def leftFee (I : Word) (j : Nat) :=
  rate false false (book j I) + rate false true (book (prev j) I)

theorem facts : ∀ j ∈ positions,
    view j j (col j) = sameBit ∧ view (prev j) j (col j) = nextBit ∧
    (extra j → view 7 j (col j) = nextBit) ∧
    bill j (side (col j)) = 0 ∧ (lanes j).Nodup ∧
    (∀ i ∈ lanes j, i ∈ positions) := by native_decide

variable {I : Word} {B : Board} {D : List Gate} {j : Nat}
def uses (j : Nat) (B : Board) := ((lanes j).map fun i => (tile i j B).length).sum

theorem sparse (h : j ∈ positions) (pure : ∀ x ∈ primary B, Pure x) :
    uses j B ≤ B.length := by
  obtain ⟨_,_,_,_,n,s⟩ := facts j h
  induction B with
  | nil => unfold uses;apply Nat.le_of_eq;apply zeros
           intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m;rfl
  | cons p B ih =>
    have v := ih (fun x m => pure x (List.mem_cons_of_mem _ m))
    have m := onlyPart (pure p.1 List.mem_cons_self) (lanes j) (fun _ => s _) n
    have a : uses j (p::B) ≤ ((lanes j).map fun i => indicator i p.1).sum + uses j B := by
      apply sumTwo
      intro i _
      simp only [tile,List.filter_cons,indicator,bne_iff_ne]
      split <;> simp [Nat.add_comm]
    rw [List.length_cons];omega

theorem tileBill (h : j ∈ positions) (f : Factor I (side (col j)) (col j) B D)
    (d : (primary B).Nodup) (p : ∀ x ∈ primary B, Pure x) :
    needed j ≤ uses j B + leftFee I j + D.length := by
  let R := book j (D.map val ++ side (col j))
  have cv (i : Nat) : cover (book i I) R (tile i j B) := by
    intro t u
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i j B) = view i j (col j) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  obtain ⟨a,b,c,z,_,s⟩ := facts j h
  have u := sound testA (feeUp false) ((eq j).trans a) (nonzero _ _ _)
    (distinct h d p) (cv j)
  have v := sound testB (feeUp true) ((eq (prev j)).trans b) (nonzero _ _ _)
    (distinct (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) d p) (cv (prev j))
  have m : rate true false R + rate true true R ≤ D.length := by
    have r := charges f.run j
    rw [z,Nat.add_zero] at r
    exact Nat.le_trans (sumRate R true) r
  unfold fee at u v
  unfold needed uses lanes leftFee
  split
  next e =>
    have w := sound testHub (fun _ _ _ _ _ _ => Nat.le_refl _) ((eq 7).trans (c e))
      (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega

/-- Only the source set is restricted. Local XORs may overlap and may
use earlier outputs. The same supplied value can feed all four ports. -/
theorem column {Q : List Gate} (h : j ∈ positions) (pure : ∀ x ∈ I, Pure x)
    (wf : containsAll I Q) (out : primary (col j) ⊆ Q.map val ++ I) :
    needed j ≤ leftFee I j + Q.length + 4 := by
  obtain ⟨B,D,f,d,n⟩ := factor wf out
  have p := fun x u => pure x (f.src u)
  have a := tileBill h f d p
  have b := sparse h p
  rw [show (col j).length = 4 from rfl] at n
  omega
#print axioms MC.Cut.column
end MC.Cut
