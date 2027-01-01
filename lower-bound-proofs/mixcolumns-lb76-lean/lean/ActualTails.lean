import ExpensiveTail
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}
variable {I : Word} {L : List Nat}

theorem actualTail (q : Frame F 2 0 3 7 u v X Y Z) (l:F.length ≤ 77)
    (hu:u ≠ 7) (hv:v ≠ 7) (uv:u ≠ v) :
    ∃ (ρ : Mask → Mask) (P : Bundle.Plan), Batch F [u,v] ρ 10 ∧ ρ Y = 0 ∧ ρ Z = 0 ∧
      Build [] P ∧ Images F P ρ ∧ Repair P ρ 10 ∧ Bundle.totalCost P = kept F ∧
      (F.filter (freeMap F ρ)).length = 4 ∧ (targets F 2 7).length = 2 ∧
      Expensive P ((targets F 2 7).map ρ) ∧
    ∃ i, (i = 1 ∨ i = 2) ∧ i ∉ [u,v] ∧ ¬Useful (stage F) i ∧
      (∃ x ∈ targets F 2 7, x &&& stripe i = stripe i) ∧
      ∃ y ∈ (targets F 2 7).map ρ,
        ((targets F 2 7).map ρ = [stripe i,y] ∨ (targets F 2 7).map ρ = [y,stripe i]) ∧
        ¬localTo i y ∧ ∀ a ∈ top P, ∀ d ∈ top P, a ^^^ d ≠ y := by
  have p := q.ok
  have fy := q.ind.2.1
  have fz := q.ind.2.2.1
  obtain ⟨σ,k,z,_⟩ := (batchNil p).addOne p q.bz.pos hv (by simp) q.bz.lane (RankEdit.Pair.present p fz) fz.1
  obtain ⟨ρ,a,h,o⟩ := k.addOne p q.byy.pos hu (by simp [uv]) q.byy.lane (RankEdit.Pair.present p fy) fy.1
  have j : ρ Z = 0 := (o _ q.bz.pos uv.symm _ q.bz.lane).trans z
  obtain ⟨P,b,im,fix,cost⟩ := a.ready p
  obtain ⟨_,sv,pc,exp,i,is,zz,nn,cc,y,hy,eq,nl,ee⟩ := projectedPrice q l a h j b im fix cost
  have len : (targets F 2 7).length = 2 := by
    rw [←List.length_map (as:=targets F 2 7) (f:=ρ)]
    rcases eq with e|e <;> rw [e] <;> rfl
  exact ⟨ρ,P,a,h,j,b,im,fix,pc,sv,len,exp,i,is,zz,nn,cc,y,hy,eq,nl,ee⟩

theorem physicalTail (q : Frame F 2 0 3 7 u v X Y Z) (m : x ∈ targets F 2 7)
    (s : i = 1 ∨ i = 2) (eq : x &&& stripe i = stripe i) :
    ∃ g ∈ F, val g &&& stripe i = stripe i ∧ val g &&& stripe 7 = X ∧
      bothSides F 2 (val g) ∧ usedAt F 2 (val g) := by
  have p := q.ok
  have d := ReaderCount.bandDistrict p q.bx
  obtain ⟨y,mw,n,k,a,e,o,rfl,z,j,b,h,l⟩ := originTarget d m
  have r := bandGap p q.bx mw n a e o z
  have e2 : k = 2 := (only7 d a e).1
  subst k
  obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mw).resolve_right
    fun h => n ((stageInfo p.fr).1 h))
  refine ⟨g,mg,?_,?_,⟨n,⟨2,a,e,o⟩,j,b,h,l⟩,o⟩
  · have : stripe i &&& Lens.window 2 = stripe i := by rcases s with rfl|rfl <;> decide
    unfold seeAt at eq;bv_decide
  have win : Lens.window 2 &&& stripe 7 = 0 := by decide
  have lane := q.bx.lane
  unfold localTo at lane;unfold Flow.rest seeAt at r;bv_decide

#print axioms actualTail
#print axioms physicalTail
end
end MC.Cut.Strip.Fold.Triad.Drop
