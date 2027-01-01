import ZoneFeed
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind Back
set_option maxHeartbeats 3300000
set_option maxRecDepth 7200
variable {j : Nat} {I : Word} {Q : List Gate}

theorem feedPrice (h : j ∈ positions) (pure : ∀ x ∈ I, Pure x)
    (wf : containsAll I Q) (out : primary (col j) ⊆ Q.map val ++ I)
    {q : Nat} (bound : Q.length ≤ q) (sp : extra j)
    (cheap : q + 4 + L Kind.diag (book j I) + L Kind.step (book (prev j) I) ≤ 17) :
    feeds (book 7 I) := by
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
    simp only [sp,if_true,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y ⊢;omega
  have hi : 7 ∈ positions := by decide
  have n0 := sound (verified diag) (growing diag) u (nonzero _ _ _) da (cv j)
  have n1 := sound (verified step) (growing step) v (nonzero _ _ _) db (cv _)
  have t := sound feedTest penaltyUp ((eq 7).trans (c sp)) (nonzero _ _ _)
    (distinct hi d p) (cv 7)
  have m := (budgets r).2.2.2.2.1
  simp only [price,due] at n0 n1
  simp only [C,sp,if_true] at size
  unfold penalty at t
  split at t
  · assumption
  omega

variable {F : List Gate}
theorem highBasis (p : Local F) (zero : delta F 3 = 0) :
    feeds (book 7 (stage F)) := by
  obtain ⟨Q,w,o,l⟩ := groupRun p (j:=3) (by decide)
  have r := (boxInfo (stage F) 3 F).2.1
  rw [if_neg (by decide)] at r
  rw [r] at w o
  have b := feedPrice (j:=3) (by decide) (purePlus p.fr) w o (Nat.le_of_eq l)
    (by decide) (by
      rw [delta,show billAt 3 = 17 by decide,feeAt,if_neg (by decide),if_neg (by decide)] at zero
      rw [bookUnit,bookUnit];omega)
  rw [bookUnit] at b
  exact b
end MC.Cut.Strip.Zones
