import CutSquare
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {I : Word} {B : Board} {D : List Gate} {j : Nat}

def left8 (I : Word) (j : Nat) :=
  fine false false (book j I) + fine false true (book (prev j) I)
def flaw (I : Word) (j : Nat) (R : Dict) :=
  missingLabel R + miss false (book j I) R + miss true (book (prev j) I) R +
    (if extra j then miss true (book 7 I) R else 0)

theorem charge8 (h : j ∈ positions) (f : Factor I (side (col j)) (col j) B D)
    (d : (primary B).Nodup) (p : ∀ x ∈ primary B, Pure x) :
    ∃ R, 8*(needed j+1) + flaw I j R ≤ left8 I j + 8*(B.length+D.length) := by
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
  have u := stronger (b:=false) ((eq j).trans a) (nonzero _ _ _) (distinct h d p) (cv j)
  have v := stronger (b:=true) ((eq (prev j)).trans b) (nonzero _ _ _)
    (distinct (s _ (List.mem_cons_of_mem _ List.mem_cons_self)) d p) (cv (prev j))
  have m : fine true false R + fine true true R + missingLabel R ≤ 8*(D.length+1) := by
    have r := charges f.run j
    rw [z,Nat.add_zero] at r
    exact Nat.le_trans (fineSum R true) (Nat.mul_le_mul_left 8 (Nat.add_le_add_right r 1))
  have size := sparse h p
  refine ⟨R,?_⟩
  rw [show threshold false = 9 from rfl] at u
  rw [show threshold true = 7 from rfl] at v
  unfold needed flaw left8
  unfold uses lanes at size
  by_cases e : extra j
  · have w := extraBound ((eq 7).trans (c e)) (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
    simp only [e,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at size ⊢
    omega
  simp only [Bool.eq_false_iff.mpr e,Bool.false_eq_true,if_false,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at size ⊢
  omega

theorem group8 {Q : List Gate} (h : j ∈ positions) (pure : ∀ x ∈ I, Pure x)
    (wf : containsAll I Q) (out : primary (col j) ⊆ Q.map val ++ I) :
    ∃ R, 8*(needed j+1) + flaw I j R ≤ left8 I j + 8*(Q.length+4) := by
  obtain ⟨B,D,f,d,n⟩ := factor wf out
  obtain ⟨R,r⟩ := charge8 h f d (fun x u => pure x (f.src u))
  rw [show (col j).length = 4 from rfl] at n
  exact ⟨R,by omega⟩
end MC.Cut
