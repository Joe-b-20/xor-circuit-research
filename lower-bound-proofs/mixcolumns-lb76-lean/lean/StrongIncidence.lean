import OneIncidence
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Shear
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh
open MC.Side (Val)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {i j : Nat} {x t : Val}

def strongScore {α : Type} (f b : α → Nib) (U : List α) (t : Nib) :=
  (∃ u ∈ U, ∃ v ∈ U, f u ^^^ f v = t) ∨
  ∃ u ∈ U, ∃ v ∈ U, f u = t ∧ b u = b v ∧ f u ≠ f v

private def activeLabels : List Val := [1,2,4,8] ++ MC.Side.targets
private def anchors := MC.Side.base ++ MC.Side.targets
private def low (v : Val) := v.extractLsb' 0 4

private theorem pureSource (p : Routes.Valid F) (s : Triple.Pair i j)
    (a : P F i j ⊆ [x]) {v : Mask} (r : v ∈ wires F) (k : nib j v = 0) :
    face i v ∈ anchors ∨ face i v = x := by
  by_cases d : face i v ∈ MC.Side.base ++ MC.Side.targets
  · exact .inl d
  rcases liveSource p s r with b | ⟨g,h,t,o,q⟩
  · exact .inl (List.mem_append.mpr (.inl b))
  have pg : pureHelper i j g := by
    unfold pureHelper aux
    rw [o,q,k,t]
    simp [d]
  have m' : face i (val g) ∈ P F i j :=
    List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨h,pg⟩,rfl⟩
  exact .inr (o.symm.trans (List.mem_singleton.mp (a m')))

/-- A pure triangle of three nonzero side labels would need the lone
pure helper on one of the other two corners. -/
private theorem noPure (m : t ∈ activeLabels) (out : t ^^^ x ∉ anchors)
    {y z w : Val} (u : y ∈ anchors ∨ y = x) (v : z ∈ anchors ∨ z = x)
    (r : w ∈ anchors ∨ w = x) (e : z ^^^ w = y) (h : low y = low t)
    (nz : low z ≠ 0) (nw : low w ≠ 0) : False := by
  have L : ∀ t ∈ activeLabels, low t ≠ 0 ∧
      (∀ y ∈ anchors, low y = low t → y = t) ∧
      (∀ z ∈ anchors, ∀ w ∈ anchors, z ^^^ w = t → low z = 0 ∨ low w = 0) := by
    native_decide
  obtain ⟨n,j,k⟩ := L _ m
  have eq : y = t := by
    rcases u with u|rfl
    · exact j _ u h
    have same : low (t ^^^ y) = 0 := by unfold low at h ⊢; bv_decide
    exact (out ((show ∀ a : Val, low a = 0 → a ∈ anchors by native_decide) _ same)).elim
  have b := e.trans eq
  rcases v with v|v <;> rcases r with r|r
  · exact (k _ v _ r b).elim nz nw
  · exact out ((show z = t ^^^ x by bv_decide) ▸ v)
  · exact out ((show w = t ^^^ x by bv_decide) ▸ r)
  unfold low at n;bv_decide

private theorem scoreTriangle (p : Routes.Valid F) (s : Triple.Pair i j)
    (a : P F i j ⊆ [x]) (m : t ∈ activeLabels) (out : t ^^^ x ∉ anchors)
    {y z w : Mask} (my : y ∈ wires F) (mz : z ∈ wires F) (mw : w ∈ wires F)
    (eq : z ^^^ w = y) (h : nib i y = low t)
    (ny : nib i y ≠ 0) (nz : nib i z ≠ 0) (nw : nib i w ≠ 0) :
    strongScore (sideLow i) (sideLow j) (M F i j) (low t) := by
  have ie : nib i z ^^^ nib i w = nib i y := by rw [←nibXor,eq]
  have je : nib j z ^^^ nib j w = nib j y := by rw [←nibXor,eq]
  by_cases l : nib j z = 0
  · by_cases r : nib j w = 0
    · have u := pureSource p s a my (by bv_decide)
      have v := pureSource p s a mz l
      have k := pureSource p s a mw r
      have q : face i z ^^^ face i w = face i y := by
        rw [←eq,face,face,face,nibXor,nibXor,BitVec.xor_append]
      exact (noPure m out u v k q (by unfold low face at *;bv_decide)
        (by unfold low face;bv_decide) (by unfold low face;bv_decide)).elim
    obtain ⟨g,u,b,c,_⟩ := lowSource p s my ny (by bv_decide)
    obtain ⟨k,v,d,e,_⟩ := lowSource p s mw nw r
    exact .inr ⟨g,u,k,v,b.trans h,by unfold sideLow;bv_decide,by unfold sideLow;bv_decide⟩
  obtain ⟨g,u,b,c,_⟩ := lowSource p s mz nz l
  by_cases r : nib j w = 0
  · obtain ⟨k,v,d,e,_⟩ := lowSource p s my ny (by bv_decide)
    exact .inr ⟨k,v,g,u,d.trans h,by unfold sideLow;bv_decide,by unfold sideLow;bv_decide⟩
  obtain ⟨k,v,d,e,_⟩ := lowSource p s mw nw r
  exact .inl ⟨g,u,k,v,by rw [sideLow,sideLow,b,d,ie,h]⟩

/-- Without a three-nonzero triangle incident to this low label,
a unit label cannot spread to other lows. A target label cannot appear. -/
private def isolatedNib (t u : Nib) : Bool :=
  if unitNibs.contains t then u == t || (u &&& t) == 0 else u != t

private theorem exitTriangle :
    ∀ t ∈ activeLabels, ∀ u v : Nib,
    isolatedNib (low t) u → isolatedNib (low t) v → ¬isolatedNib (low t) (u ^^^ v) →
    u ≠ 0 ∧ v ≠ 0 ∧ u ^^^ v ≠ 0 ∧
    (u = low t ∨ v = low t ∨ u ^^^ v = low t) := by native_decide

theorem neededStrong (p : Routes.Valid F) (s : Triple.Pair i j) (a : P F i j ⊆ [x])
    (_b : x ∉ MC.Side.base ++ MC.Side.targets) :
    ∀ u ∈ needed x, strongScore (sideLow i) (sideLow j) (M F i j) u := by
  intro u v
  obtain ⟨t,q,rfl⟩ := List.mem_map.mp v
  obtain ⟨m,w⟩ := List.mem_filter.mp q
  have out : t ^^^ x ∉ anchors := by simpa [anchors] using w
  apply Classical.byContradiction
  intro no
  have tab : activeLabels.all (fun t =>
      (inputs.all fun y => isolatedNib (low t) (nib i y)) &&
      outputs.any fun y => !isolatedNib (low t) (nib i y)) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨ins,outs⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab t m)
  obtain ⟨y,r,h⟩ := List.any_eq_true.mp outs
  apply (show ¬ isolatedNib (low t) (nib i y) by simpa using h)
  apply ancestors (P:=fun y => isolatedNib (low t) (nib i y)) p.ok.1 _ _ (p.ok.2 _ r)
  · intro z u _
    exact List.all_eq_true.mp ins z u
  intro g k l r
  apply Classical.byContradiction
  intro miss
  obtain ⟨ma,mb⟩ := Flow.parents p k
  have mc : val g ∈ wires F := tailVal (List.mem_map_of_mem k)
  have ie : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  rw [ie] at miss
  obtain ⟨na,nb,nc,d⟩ := exitTriangle t m _ _ l r miss
  rw [←ie] at nc d
  apply no
  rcases d with d|d|d
  · exact scoreTriangle p s a m out ma mb mc (by unfold val;bv_decide) d na nb nc
  · exact scoreTriangle p s a m out mb ma mc (by unfold val;bv_decide) d nb na nc
  exact scoreTriangle p s a m out mc ma mb rfl d nc na nb

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Shear
