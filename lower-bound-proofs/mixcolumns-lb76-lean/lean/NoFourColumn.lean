import DegreeColumns
import StrongIncidence
import OneDemand
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Bipolar (distinctKeys scored column columnFour memColumn)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section

/-- A four-cell column uses all available repetitions. A label outside
    its four rows would have to be the XOR of two rows in the column. -/
theorem noFourColumn {U : List (Nib × Nib)} {x : MC.Side.Val}
    (nx : x ∉ MC.Side.base ++ MC.Side.targets)
    (nd : U.Nodup) (n : U.length ≤ 8) (s : 5 ≤ (distinctKeys Prod.snd U).length)
    (f : (distinctKeys Prod.fst U).length ≤ 5)
    (nz : ∀ u ∈ U, u.1 ≠ 0)
    (a : ∀ t ∈ needed x, scored Prod.fst Prod.snd U t)
    (b : ∀ t ∈ needed x, strongScore Prod.fst Prod.snd U t)
    (j : Nib) : (MC.Bipolar.column U j).length ≤ 3 := by
  apply Nat.le_of_not_gt
  intro big
  obtain ⟨_,_,_,single,L,d,k,r,h⟩ := columnFour nd n s (j:=j) big
  have cells {u v : Nib × Nib} (m : u ∈ U) (q : v ∈ U)
      (l : u.2 = v.2) (e : u.1 ≠ v.1) : u.1 ∈ L ∧ v.1 ∈ L := by
    have t : u.2 = j := by
      apply Classical.byContradiction
      intro no
      have sub : [u,v] ⊆ MC.Bipolar.column U u.2 := by
        intro y w
        simp at w
        rcases w with rfl|rfl
        · exact memColumn.mpr ⟨m,rfl⟩
        exact memColumn.mpr ⟨q,l.symm⟩
      have ne : u ≠ v := fun eq => e (congrArg Prod.fst eq)
      have size := subLen (show [u,v].Nodup by simp [ne]) sub
      have := single _ no
      change 2 ≤ _ at size
      omega
    exact ⟨(h _).mpr (by rw [←t];exact m),(h _).mpr (by rw [←t,l];exact q)⟩
  apply notFour nx L (by omega)
  intro t w
  by_cases inside : t ∈ L
  · exact .inl inside
  right
  have z : t ≠ 0 := fun e => (facts _ nx).2.1 (e ▸ w)
  rcases a t w with ⟨u,m,q⟩|⟨u,m,v,o,l,e⟩
  · have inc : t :: L ⊆ distinctKeys Prod.fst U := List.cons_subset.mpr
      ⟨q ▸ MC.Bipolar.mem Prod.fst m,k⟩
    have eq := permTight (List.nodup_cons.mpr ⟨inside,d⟩) inc (by rw [List.length_cons,r];exact f)
    have rest {v : Nib × Nib} (o : v ∈ U) (e : v.1 ≠ t) : v.1 ∈ L :=
      (List.mem_cons.mp (eq.mem_iff.mpr (MC.Bipolar.mem Prod.fst o))).resolve_left e
    rcases b t w with ⟨v,l,y,g,e⟩|⟨v,l,y,g,c,o,diff⟩
    · have n1 := nz v l
      have n2 := nz y g
      exact ⟨v.1,rest l (by bv_decide),y.1,rest g (by bv_decide),e⟩
    exact (inside (c ▸ (cells l g o diff).1)).elim
  have ne : u.1 ≠ v.1 := by bv_decide
  obtain ⟨c,y⟩ := cells m o l ne
  exact ⟨_,c,_,y,e⟩

#print axioms noFourColumn
end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
