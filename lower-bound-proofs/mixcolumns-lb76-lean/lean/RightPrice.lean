import RightBasis
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
open Kind Back Back.Edge

def evenList : List Nib := [3,5,6,9,10,12,15]
def narrow (r : Dict) := (evenList.filter fun x => decide (inside x r)).length ≤ 3
instance (r : Dict) : Decidable (narrow r) := inferInstanceAs (Decidable (_ ≤ _))

theorem notRich {a b c d : Nib} {r : Dict} (s : narrow r)
    (x : inside a r) (y : inside b r) (z : inside c r) (w : inside d r) : ¬rich a b c d := by
  intro u
  simp only [rich,Bool.and_eq_true,bne_iff_ne] at u
  rcases u with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ab⟩,ac⟩,ad⟩,bc⟩,bd⟩,cd⟩
  have k : [a,b,c,d].Nodup := by simp [ab,ac,ad,bc,bd,cd]
  have f (i : Nib) (e : evenLabel i) (v : inside i r) :
      i ∈ evenList.filter fun x => decide (inside x r) :=
    List.mem_filter.mpr ⟨(show ∀ i, evenLabel i → i ∈ evenList by native_decide) _ e,decide_eq_true v⟩
  have h := subLen k (List.cons_subset.mpr ⟨f _ ha x,List.cons_subset.mpr
    ⟨f _ hb y,List.cons_subset.mpr ⟨f _ hc z,List.cons_subset.mpr ⟨f _ hd w,List.nil_subset _⟩⟩⟩⟩)
  unfold narrow at s
  simp only [List.length_cons,List.length_nil] at h;omega

def leastA (x r : Dict) := [9-price Kind.diag x r,10-price first x r,
  10-basePrice endA x r,9-basePrice nearA x r,9-basePrice innerA x r].foldl max 0

theorem prices : ∀ x ∈ nearSet, ∀ r : Dict,
    11 ≤ L first x + cost r + leastA x r ∧
    (L first x + cost r + leastA x r ≤ 11 → narrow r) := by native_decide

theorem priceA {A : Tile} {x r : Dict} (m : x ∈ nearSet) (e : mat A = sameBit)
    (z : ∀ p ∈ A, p.1 ≠ 0) (n : (A.map Prod.fst).Nodup) (c : cover x r A) :
    11 ≤ L first x + cost r + A.length ∧
      (L first x + cost r + A.length ≤ 11 → narrow r) := by
  have a := sound (verified Kind.diag) (growing Kind.diag) e z n c
  have b := sound (verified first) (growing first) e z n c
  have d := sound (reverseChecks endA) (upEdge endA) e z n c
  have f := sound (reverseChecks nearA) (upEdge nearA) e z n c
  have g := sound (reverseChecks innerA) (upEdge innerA) e z n c
  obtain ⟨h,k⟩ := prices x m r
  simp only [due,goal] at a b d f g
  have y : leastA x r ≤ A.length := by
    simp only [leastA,List.foldl_cons,List.foldl_nil];omega
  exact ⟨by omega,fun t => k (by omega)⟩
end MC.Cut.Strip.Right
