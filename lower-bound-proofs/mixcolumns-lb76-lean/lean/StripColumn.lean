import StripProject
import StripPrices
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Kind
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
variable {I J : Word} {B : Board} {D Q : List Gate} {i j : Nat}

def ak (j : Nat) := if freePos j then Kind.free else if freePos (prev j) then first else diag
def bk (j : Nat) := if j = 0 then Kind.free else if freePos (prev j) then start else step
def req (j : Nat) := due (ak j) + (if j = 0 then 0 else due (bk j))
def src (I : Word) (i : Nat) : Dict := if freePos i then 2047 else book i I
def quota (I : Word) (j : Nat) := L (ak j) (src I j) + L (bk j) (src I (prev j))

theorem relation : ∀ j ∈ positions, target (ak j) = sameBit ∧
    (j ≠ 0 → target (bk j) = nextBit) ∧
    (j ≠ 0 → prev j ∈ positions) := by native_decide

theorem pairCost (j : Nat) (h : j ∈ positions) (r : Dict) :
    R (ak j) r + R (bk j) r ≤ cost r := by
  have name : (ak j,bk j) ∈ [(Kind.free,Kind.free),(first,start),(diag,step),(Kind.free,step)] :=
    (show ∀ k ∈ positions, (ak k,bk k) ∈
      [(Kind.free,Kind.free),(first,start),(diag,step),(Kind.free,step)] by native_decide) _ h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at name
  obtain ⟨_,z,_,b,d,e,_⟩ := budgets r
  rcases name with ⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩ <;> rw [m,n] <;> omega

theorem column (h : j ∈ positions) (p : ∀ x ∈ I, Pure x) (q : Permits I J j)
    (wf : containsAll J Q) (out : primary (col j) ⊆ Q.map val ++ J) :
    req j ≤ quota I j + Q.length + 4 := by
  obtain ⟨C,E,f,n,t⟩ := trim wf out
  let r := book j (E.map val ++ side (col j))
  have pure : ∀ x ∈ primary C, Pure x := fun x m => (allowedSource h q p (f.src m)).1
  have cv (i : Nat) (hi : i ∈ positions) : cover (src I i) r (tile i j C) := by
    intro x m
    obtain ⟨w,s,rfl⟩ := List.mem_map.mp m
    have l := (List.mem_filter.mp s).1
    refine ⟨?_,booked j (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
    unfold src;split
    · exact (show ∀ y : Nib, inside y 2047 by native_decide) _
    next off =>
      exact (allowedSource h q p (f.src (List.mem_map_of_mem (f:=Prod.fst) l))).2 i hi
        (Bool.eq_false_iff.mpr off)
  have bound (k : Kind) (i : Nat) (hi : i ∈ positions)
      (a : view i j (lift (mask j) (col j)) = target k) :
      due k ≤ (tile i j C).length + L k (src I i) + R k r := by
    have z : mat (tile i j C) = target k := by
      rw [see,←a];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
    rw [Nat.add_assoc]
    exact sound (verified k) (growing k) z (nonzero _ _ _) (distinct hi n pure) (cv _ hi)
  obtain ⟨m,w,_⟩ := access _ h
  obtain ⟨a,b,u⟩ := relation _ h
  have v := bound (ak j) j h (m.trans a.symm)
  have price : R (ak j) r + R (bk j) r ≤ E.length := by
    have k := charges f.run j
    rw [(facts _ h).2.2.2.1,Nat.add_zero] at k
    exact Nat.le_trans (pairCost j h r) k
  have count := sparse h pure
  unfold uses lanes at count
  unfold req quota
  simp only [List.map_cons,List.sum_cons] at count
  split
  · omega
  next neq =>
    have y := bound (bk j) _ (u neq) ((w neq).trans (b neq).symm)
    omega
#print axioms MC.Cut.Strip.column
end MC.Cut.Strip
