import JointHelpers
import SideTune
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 1900000
set_option maxRecDepth 12000
variable {F : List Gate} {x y : Mask} {g h : Gate} {i j : Nat}

theorem outsideLane (p : Valid F) (ij : Pair i j) (sz : Small F) :
    ∃ g ∈ F, helper g ∧ nib j (val g) ≠ 0 ∧ nib i (val g) ∉ laneSet ∧
      ∃ y ∈ wires F, nib j (val g) = nib j y ∧ nib i (val g) ^^^ nib i y ∉ laneSet ++ units := by
  obtain ⟨x,m,y,n,b,e,v⟩ := mixedSplit p ij sz
  have lift (x y : Mask) (m : x ∈ wires F) (n : y ∈ wires F)
      (b : nib j x ≠ 0) (e : nib j x = nib j y) (k : nib i x ∉ laneSet)
      (v : nib i x ^^^ nib i y ∉ laneSet ++ units) :
      ∃ g ∈ F, helper g ∧ nib j (val g) ≠ 0 ∧ nib i (val g) ∉ laneSet ∧
        ∃ y ∈ wires F, nib j (val g) = nib j y ∧ nib i (val g) ^^^ nib i y ∉ laneSet ++ units := by
    have z : nib i x ≠ 0 := fun w => k (w ▸ (by decide : (0:Nib) ∈ laneSet))
    obtain ⟨g,u,c,a,d⟩ := helperSource p ij m z b
    exact ⟨g,u,c,by rw [d];exact b,by rw [a];exact k,y,n,d.trans e,by rw [a];exact v⟩
  by_cases a : nib i x ∈ laneSet
  · have u : nib i y ∉ laneSet := by
      intro t
      exact v (List.mem_append.mpr (.inl
        ((by decide +kernel : ∀ r ∈ laneSet, ∀ s ∈ laneSet, r ^^^ s ∈ laneSet) _ a _ t)))
    exact lift y x n m (by rw [←e];exact b) e.symm u (by rw [BitVec.xor_comm];exact v)
  exact lift x y m n b e a v

theorem rigid (p : Valid F) (ij : Pair i j) (sz : Small F)
    (m : g ∈ F) (u : helper g) (a : nib j (val g) ≠ 0) (b : nib i (val g) ∉ laneSet)
    (n : h ∈ F) (v : helper h) (c : nib j (val h) ≠ 0) (d : nib i (val h) ∉ laneSet) :
    nib j (val g) = nib j (val h) := by
  apply Classical.byContradiction;intro k
  obtain ⟨P,l,t,y,z⟩ := tuning p ij g h a b (Ne.symm k) (.inr ⟨c,d⟩)
  have sub : ∀ e, P e → helper e := by
    intro e r
    have h := t _ r
    simp [helper,h.1,h.2.1]
  have := collide sz m n u v P l sub y z
  exact k (by rw [this])

theorem cannotMiss (p : Valid F) (ij : Pair i j) (sz : Small F)
    (n : h ∈ F) (v : helper h) : nib i (val h) ≠ 0 := by
  intro w
  obtain ⟨g,m,u,a,b,_⟩ := outsideLane p ij sz
  obtain ⟨P,l,t,y⟩ := tuneOne p ij g a b
  have sub : ∀ e, P e → helper e := by
    intro e r
    have h := t _ r
    simp [helper,h.1,h.2.1]
  have e := collide sz m n u v P l sub y (fun z => (t _ z).2.2 w)
  exact b (by rw [e,w];decide)

private theorem unitInfo : ∀ a ∈ units, a ≠ 0 ∧ a ∉ laneSet := by decide

/-- Seven nonterminal live gates are needed. If six sufficed, varying
the free high part would force the same opposite-side nibble at every
exceptional helper. The first live gate then fixes both such nibbles. -/
theorem sevenHelpers (p : Valid F) : 7 ≤ (F.filter helper).length := by
  apply Nat.le_of_not_gt;intro lo
  have sz : Small F := by unfold Small;omega
  obtain ⟨h,n,l,r,f⟩ := firstShape p
  have v : helper h := by simp [helper,l,r]
  have s : Pair 0 3 := .inl ⟨rfl,rfl⟩
  have t : Pair 3 0 := .inr ⟨rfl,rfl⟩
  have a := cannotMiss p s sz n v
  have b := cannotMiss p t sz n v
  obtain ⟨u,w⟩ := (f.resolve_left a).resolve_left b
  have d := (unitInfo _ u).2
  have e := (unitInfo _ w).2
  obtain ⟨g,m,z,j,i,y,o,k,q⟩ := outsideLane p s sz
  have eq := rigid p s sz m z j i n v b d
  have other (x : Mask) (mx : x ∈ wires F) (nx : nib 3 x = nib 3 (val h)) (nz : nib 0 x ≠ 0) :
      nib 0 x = nib 0 (val h) := by
    obtain ⟨g',m',z',u',v'⟩ := helperSource p s mx nz (by rw [nx];exact b)
    rw [←u']
    exact rigid p t sz m' z' (by rw [u'];exact nz) (by rw [v',nx];exact e) n v a e
  have r := other _ (tailVal (List.mem_map_of_mem (f:=val) m)) eq
    (cannotMiss p s sz m z)
  apply q
  rw [r]
  by_cases zero : nib 0 y = 0
  · rw [zero,show nib 0 (val h) ^^^ (0:Nib) = nib 0 (val h) by bv_decide];exact List.mem_append.mpr (.inr u)
  rw [other _ o (k.symm.trans eq) zero,BitVec.xor_self]
  decide

theorem special78 (p : Valid F) (h : Lens.affected F ⊆ [0,3]) : 78 ≤ F.length := by
  have := charge p h;have := extraCost F;have := sixteen p;have := sevenHelpers p;have := eleven p
  omega

#print axioms special78
end MC.Cut.Strip.Fold.Triad.Triple
