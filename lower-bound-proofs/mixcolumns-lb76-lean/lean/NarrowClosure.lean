import OnlyMixed
import MixedSeen
import ThreeCost

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask} {g : Gate}

private theorem rowKept (m : x ∈ shortRows) : kept x :=
  List.all_eq_true.mp (show shortRows.all kept by native_decide) _ m

private theorem rowNZ (m : x ∈ shortRows) : sig (code x) ≠ 0 :=
  bne_iff_ne.mp (List.all_eq_true.mp (show shortRows.all (fun y => sig (code y) != 0)
    by native_decide) _ m)

private theorem keptOr (p : Valid F) (m : x ∈ wires F) (q : kept x) :
    easy F x ∨ code x ∈ plainCodes F := by
  rcases easyOr p m (Bool.and_eq_true_iff.mp q).1 with t|⟨t,_⟩
  · exact .inl t
  by_cases e : easy F x
  · exact .inl e
  have n : x ∉ stage F := fun w => e (.inl w)
  have r : x ∉ shortRows := fun w => e (.inr (.inl w))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro h;apply e;right;right;unfold code nib;unfold stripe at h;bv_decide
  obtain ⟨j,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
    (fun w => n ((stageInfo p.fr).1 w)))
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
  have d : j ∈ F.filter (plain F) := List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr
    ⟨by simp [outside,a,n,r];exact u,b⟩⟩
  exact .inr (List.mem_map_of_mem d)

private theorem pureSupply (p : Valid F) (a0 : Narrow F) (d : (direct F).length = 0) :
    ∀ t ∈ goal, provided F (plainCodes F) t := by
  intro t hm
  rw [←goals] at hm
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp hm
  have e : ∃ g ∈ F, val g = x := by
    rcases List.mem_append.mp m with y|y
    · exact Fifth.hasGate p y
    exact Six.hasGate p y
  obtain ⟨g,j,rfl⟩ := e
  have v := narrowParents p a0 j (rowKept m) (rowNZ m)
  obtain ⟨a,b⟩ := Flow.parents p j
  obtain ⟨l,r⟩ := stampEarly p.ok.1 p.fr j
  have ab : code (val g) = code g.1 ^^^ code g.2 := codeXor _ _
  rcases keptOr p a v.1 with v1|v1 <;>
    rcases keptOr p b v.2 with w|w
  · have k : val g ∈ direct F := directEasy p m j v1 w
    have := List.length_pos_of_mem k
    omega
  · exact .inl ⟨_,w,_,m,rfl,_,v1,l,by rw [ab];bv_decide⟩
  · exact .inl ⟨_,v1,_,m,rfl,_,w,r,by rw [ab];bv_decide⟩
  exact .inr ⟨_,v1,_,w,ab⟩

private theorem nzPlain (F : List Gate) : ∀ x ∈ plainCodes F, x ≠ 0 := by
  intro x m
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
  have h := (Bool.and_eq_true_iff.mp (List.mem_filter.mp k).2).1
  simp only [outside,Bool.and_eq_true,bne_iff_ne] at h
  have w := h.1.1.2
  unfold code nib;unfold stripe at w;bv_decide

private theorem stageKept (p : Valid F) (m : g ∈ F) (s : val g ∈ stage F)
    (q : kept (val g)) (n : val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0) :
    kept g.1 ∧ kept g.2 := by
  obtain ⟨l,r⟩ := (stageInfo p.fr).2.2.2.1 _ m s
  let M := stripe 0 ||| stripe 1 ||| stripe 2 ||| stripe 3 ||| stripe 7
  have clean (x : Mask) (k : x ∈ stage F) : x &&& M = 0 ∨ x &&& M = x := by
    by_cases a : x = 0
    · simp [a]
    obtain ⟨j,b,t⟩ := Lens.someLane a
    have w := (stageInfo p.fr).2.2.1 _ k _ b t
    have z : stripe j &&& M = 0 ∨ stripe j &&& M = stripe j :=
      (show ∀ i ∈ positions, stripe i &&& M = 0 ∨ stripe i &&& M = stripe i by decide) j b
    unfold localTo at w
    bv_decide
  have u := clean _ l
  have v := clean _ r
  unfold M at u v
  simp only [kept,noise,Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
    bne_eq_false_iff_eq,beq_iff_eq,val] at q n ⊢
  bv_decide


theorem onlyMixedClosed (p : Valid F) (a : Narrow F) (s : ZeroStage F)
    (d : (direct F).length = 0) (c : (plainCodes F).length = 4) :
    ∀ g ∈ F, val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 → kept (val g) →
      kept g.1 ∧ kept g.2 := by
  intro g j h q
  by_cases e : val g ∈ stage F
  · exact stageKept p j e q h
  apply narrowParents p a j q
  by_cases r : val g ∈ shortRows
  · exact rowNZ r
  obtain ⟨v,w⟩ := Bool.and_eq_true_iff.mp q
  have t : g ∈ F.filter (plain F) := List.mem_filter.mpr ⟨j,Bool.and_eq_true_iff.mpr
    ⟨by simp [outside,v,e,r];exact h,w⟩⟩
  exact noZeroSig p s c (nzPlain F) (pureSupply p a d) (List.mem_map_of_mem t)

/-- A sole mixed helper cannot carry any of the four plain helpers at
    fifteen incoming gates. Using the same high-only argument eliminates
    the five-helper profile with one mixed and four plain helpers. -/
theorem noOneFour (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (x : profile F = (0,15,2,1,4,0,0)) : False := by
  have t := tightPlan p.ok l s
  simp only [profile,Prod.mk.injEq] at x
  obtain ⟨_,i,j,k,c,_,d⟩ := x
  have a : Narrow F := by
    refine ⟨k,?_⟩
    intro g m v
    have w := Exterior.constrained p.ok t.boundary4 (Nat.le_of_eq i) (Exterior.touch p.ok m v)
    simp only [sig,code,nib,Exterior.tag,stripe,Mask,Code] at w ⊢
    bv_decide
  have q := fedReadyBound p s t.feed
  have r := t.stage
  have z : ZeroStage F := by unfold ZeroStage;omega
  have b := highCore kept p (fun _ w => (Bool.and_eq_true_iff.mp w).1)
    (List.all_eq_true.mp (show ([5,13,21,29,6,14,22,30].map MC.row).all kept by native_decide)) (onlyMixedClosed p a z d c)
  have := separateBound p b
  have := t.charge
  have := Exterior.visiblePartition F
  omega


/-- If there is one direct row, the three remaining pure helpers would
    need to cover seven rows, but even the relaxation covers only six. -/
theorem noOneThree (p : Valid F) (l : F.length ≤ 76) (s : Plan88 F)
    (x : profile F = (0,15,2,1,3,0,1)) : False := by
  have t := tightPlan p.ok l s
  simp only [profile,Prod.mk.injEq] at x
  obtain ⟨_,i,_,k,c,u,d⟩ := x
  have a : Narrow F := by
    refine ⟨k,?_⟩
    intro g m v
    have w := Exterior.constrained p.ok t.boundary4 (Nat.le_of_eq i) (Exterior.touch p.ok m v)
    simp only [sig,code,nib,Exterior.tag,stripe,Mask,Code] at w ⊢
    bv_decide
  have cover : 8 ≤ (Exterior.captured F shortRows).length + (direct F).length +
      (strongSeries (plainCodes F)).length := by
    apply countOfCover p
    intro g j m _ _
    have w := narrowParents p a j (rowKept m) (rowNZ m)
    have r : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
    have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
    have b : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
    obtain ⟨f,o⟩ := Flow.parents p j
    rcases keptOr p f w.1 with e|e <;> rcases keptOr p o w.2 with y|y
    · exact .inl (directEasy p m j e y)
    · exact .inr (strongHitSeries y (nzPlain F _ y) r (by rw [b];exact easyAvail p e))
    · exact .inr (strongHitSeries e (nzPlain F _ e) r (by rw [l];exact easyAvail p y))
    right;unfold val at r ⊢;rw [codeXor] at r ⊢
    exact strongPairSeries e y r
  have := strongBound (plainCodes F) (by omega)
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open Routes ShortCover
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
variable {F : List Gate}

/-- At 76 physical gates, all cost-88 auxiliary plans are impossible. -/
theorem noPlan88 (ok : Computes F) (l : F.length ≤ 76) : ¬Plan88 F := by
  intro s
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have a := planTwo ok l s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a
  exact a.elim (noOneThree p l s) (noOneFour p l s)

theorem plans89 (ok : Computes F) (l : F.length ≤ 76)
    (P : Bundle.Plan) (h : P.root = F) (v : Bundle.Valid P) : 89 ≤ Bundle.totalCost P := by
  have := Bundle.cost88 v
  have n : Bundle.totalCost P ≠ 88 := fun e => noPlan88 ok l ⟨P,h,v,e⟩
  omega

theorem plan77 (ok : Computes F) (s : Plan88 F) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt
  intro l
  exact noPlan88 ok (by omega) s

#print axioms noPlan88
end MC.Cut.Strip.Fold.Triad.QuietRoutes
