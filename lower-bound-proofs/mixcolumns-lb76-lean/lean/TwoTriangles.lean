import No2356
import SharingResult

namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Exterior
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

def twoOf (L : List Nat) (i j k : Nat) : Prop :=
  (i ∈ L ∧ j ∈ L) ∨ (i ∈ L ∧ k ∈ L) ∨ (j ∈ L ∧ k ∈ L)

private theorem twoOf_of_pairs {L : List Nat} {i j k : Nat}
    (ij : i ∈ L ∨ j ∈ L) (ik : i ∈ L ∨ k ∈ L) (jk : j ∈ L ∨ k ∈ L) : twoOf L i j k := by
  rcases ij with a|b
  · exact jk.elim (fun b => .inl ⟨a,b⟩) (fun c => .inr (.inl ⟨a,c⟩))
  exact ik.elim (fun a => .inl ⟨a,b⟩) (fun c => .inr (.inr ⟨b,c⟩))

theorem triangleCount {L : List Nat} (a : twoOf L 0 3 7) (b : twoOf L 2 5 6) : 4 ≤ L.length := by
  have choices {i j k : Nat} (v : twoOf L i j k) :
      ∃ x ∈ [[i,j],[i,k],[j,k]], x ⊆ L := by
    rcases v with ⟨r,t⟩|⟨r,t⟩|⟨r,t⟩
    · exact ⟨[i,j],by simp,by simp [r,t]⟩
    · exact ⟨[i,k],by simp,by simp [r,t]⟩
    exact ⟨[j,k],by simp,by simp [r,t]⟩
  obtain ⟨A,i,s⟩ := choices a
  obtain ⟨B,j,t⟩ := choices b
  obtain ⟨len,nd⟩ := (show ∀ x ∈ [[0,3],[0,7],[3,7]], ∀ y ∈ [[2,5],[2,6],[5,6]],
    (x ++ y).length = 4 ∧ (x ++ y).Nodup by decide) A i B j
  rw [←len]
  exact subLen nd (fun _ m => (List.mem_append.mp m).elim (fun q => s q) (fun q => t q))

/-- Every pair within either triple must include an affected block.
    Minimality of the submitted circuit follows from the known lower bound. -/
theorem triangles76 (ok : Computes F) (l : F.length ≤ 76) :
    twoOf (affected F) 0 3 7 ∧ twoOf (affected F) 2 5 6 := by
  have p : Valid F := MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have a := mustCross p (by omega)
  have b := wrapAt76 ok l
  have c : 3 ∈ affected F ∨ 7 ∈ affected F := by
    apply Classical.byContradiction;intro h
    have cl : Clean F [3,4,7] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j m;simp at m
      rcases m with rfl|rfl|rfl
      · exact fun v => h (.inl v)
      · exact fun v => h (.inl v)
      exact fun v => h (.inr v))
    have := clean347 p cl
    have := MC.Peel.support015 ok
    omega
  refine ⟨twoOf_of_pairs a b c,?_⟩
  have d : 5 ∈ affected F ∨ 6 ∈ affected F := by
    apply Classical.byContradiction;intro h
    have cl : Clean F [5,6] := cleanOf F (by decide) (List.Subset.refl _) (by
      intro j m;simp at m
      rcases m with rfl|rfl
      · exact fun v => h (.inl v)
      exact fun v => h (.inr v))
    have := clean56AtLeast77 ok cl
    omega
  rcases QuietRoutes.required ok l with e|e
  · exact twoOf_of_pairs (.inl e) (.inl e) d
  exact .inr (.inr e)

theorem triangleFour (ok : Computes F) (l : F.length ≤ 76) : 4 ≤ (affected F).length :=
  (triangles76 ok l).elim triangleCount

/-- Any failure of one of the two conditions costs at least 77 gates. -/
theorem triangle77 (ok : Computes F)
    (h : ¬twoOf (affected F) 0 3 7 ∨ ¬twoOf (affected F) 2 5 6) :
    77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  obtain ⟨a,b⟩ := triangles76 ok (by omega)
  exact h.elim (fun q => q a) (fun q => q b)

theorem fullEndpoint (ok : Computes F) (l : F.length ≤ 76) :
    F.length = 76 ∧ 4 ≤ (affected F).length ∧
    twoOf (affected F) 0 3 7 ∧ twoOf (affected F) 2 5 6 ∧
    97 ≤ routedCost F ∧ 21 + Routes.absent F ≤ Routes.repeats F ∧
    (¬safe F [] ∨ 6 + over F ≤ debt F []) ∧
    34 + Hybrid.saved (Hybrid.canonical F) F ≤ F.length ∧
    (Hybrid.saved (Hybrid.canonical F) F ≤ 42) := by
  obtain ⟨e,a,b⟩ := routed97 ok l
  obtain ⟨c,d⟩ := triangles76 ok l
  have h := (Hybrid.universal ok).2
  exact ⟨e,triangleCount c d,c,d,a,b,necessaryExits ok l,h,by omega⟩

#print axioms fullEndpoint
end
end MC.Cut.Strip.Fold.Triad.Core
