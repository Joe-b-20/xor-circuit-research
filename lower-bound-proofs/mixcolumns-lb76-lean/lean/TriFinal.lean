import TriPressure
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

variable {u v : Nat}
def nonUnits := keys.filter (fun a => !atoms4.contains a)
def available (F : List Gate) (i : Nat) := nonUnits.filter (fun a => (stage F).contains (spread i a))

theorem Heavy.stock (h : Heavy F s t u v X Y Z) :
    72 + (buyers F X).length + (available F (shared s u v)).length ≤ F.length := by
  obtain ⟨_,_,_,L,nd,c,v1⟩ := h
  let test := fun a => (stage F).contains (spread (shared s u v) a)
  have sub : L ⊆ nonUnits.filter (fun a => !test a) := by
    intro a m;obtain ⟨u,v,_⟩ := v1 a m
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨allKeys a,by simp [u]⟩,by simp [test,v]⟩
  have sum (S : List Nib) : (S.filter test).length + (S.filter fun a => !test a).length = S.length := by
    induction S with
    | nil => rfl
    | cons a S ih =>
      cases h : test a <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ↓reduceIte,List.length_cons] <;> omega
  have j := sum nonUnits
  have n : nonUnits.length = 11 := by decide
  have w := subLen nd sub
  change 72 + (buyers F X).length + (nonUnits.filter test).length ≤ F.length
  omega

def Remaining (F : List Gate) :=
  ∃ s t X, LastCase F s t X ∧ (t = 7 ∨ ∃ a, Double F s a ∧
    85 ≤ F.length + (bridges F s (val a.2)).length ∧
      ∃ u ∈ positions, ∃ v ∈ positions, localTo u a.2.1 ∧ localTo v a.2.2 ∧
      options s u v ∧ t ≠ shared s u v ∧
      74 + (available F (shared s u v)).length ≤ F.length)

theorem narrowed (floor : Floor88) (p : Valid F) (ind : Independent3 F)
    (k : Cases F r s t X) (l : F.length ≤ 77) : Remaining F := by
  have y := lastCase floor p ind k l
  refine ⟨s,t,X,y,?_⟩
  by_cases z : t = 7
  · exact .inl z
  obtain ⟨a,m,_,_,_,u,b,v,c,_,d,e,w⟩ := y
  obtain ⟨g,n,_⟩ := w z
  have h := g.stock
  have := k.readers
  exact .inr ⟨a,m,n,u,b,v,c,d,e,g.1,Ne.symm g.2.1,by omega⟩

/-- The delegation to the historical cost, rank and routing theorems
    is explicit. The premise R is an arbitrary condition on the fresh program. -/
theorem frontier {R : List Gate → Prop} (floor : Floor88)
    (rank : ∀ {K : List Gate}, Valid K → K.length ≤ 79 → Independent3 K ∨ PairCase K)
    (route : ∀ {K : List Gate}, Valid K → K.length ≤ 77 → R K → ∃ r s t X, Cases K r s t X)
    (h : Computes G) (l : G.length ≤ 77) :
    ∃ F, Valid F ∧ F.length ≤ G.length ∧ Independent3 F ∧
      (∃ r, ∃ a ∈ arrivals F r, ¬localTo 7 (Portals.signal F a)) ∧ (R F → Remaining F) := by
  obtain ⟨F,p,n,ind,y⟩ := RankEdit.Pair.viaRanks rank h l
  refine ⟨F,p,n,ind,y,?_⟩
  intro c
  obtain ⟨r,s,t,X,k⟩ := route p (by omega) c
  exact narrowed floor p ind k (by omega)

end Triad
end
end MC.Cut.Strip.Fold
