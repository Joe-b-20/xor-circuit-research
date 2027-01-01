import ArchCredit
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
theorem onePrice (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (m : T ∈ stage F) (nz : T ≠ 0) :
    ∃ f : Nib, dot f (nib t T) ∧ ∃ P, Build [] P ∧ T ∈ top P ∧
      Images F P (project t T f) ∧ Bundle.totalCost P + globalCost (t == 7) f ≤ kept F + price t (nib t T) := by
  obtain ⟨f,d,K,n,h,v,_,r⟩ := priced p s l m nz
  obtain ⟨P,b,_,y,w,c⟩ := r _ emptyBuild
  have z : Bundle.totalCost (⟨[],fun _ => []⟩ : Bundle.Plan) = 0 := by decide
  obtain ⟨Q,e,inc,u,k⟩ := skipStage p p.ok.1 (List.Subset.refl _) (add t T f)
    (stagePure p s l f) h b w
  have cap : K ⊆ (F.filter (fun g => K.contains (val g))).map val := by
    intro x z
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (v z)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr z⟩)
  have := subLen n cap;rw [List.length_map] at this
  exact ⟨f,d,Q,e,inc y,fun _ q => u _ ((stageInfo p.fr).2.1 q) q,by unfold kept;omega⟩
theorem twoPrices (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (nx : X ≠ 0) (ny : Y ≠ 0) (tw : t ≠ w) :
    ∃ f u, dot f (nib t X) ∧ dot u (nib w Y) ∧
    ∃ P, Build [] P ∧ X ∈ top P ∧ Y ∈ top P ∧ Images F P (double t w X Y f u) ∧
      Bundle.totalCost P + globalCost (t == 7) f + globalCost (w == 7) u ≤ kept F + price t (nib t X) + price w (nib w Y) := by
  obtain ⟨f,h,K,nd,st,vs,loc,r⟩ := priced p a m x nx
  obtain ⟨u,d,L,ld,sl,ls,ll,g⟩ := priced p b n y ny
  obtain ⟨Q,c,_,x1,m1,cap⟩ := r _ emptyBuild
  obtain ⟨P,j,inc,y1,m2,lim⟩ := g _ c
  have z : Bundle.totalCost (⟨[],fun _ => []⟩ : Bundle.Plan) = 0 := by decide
  have nd1 : (K ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨nd,ld,?_⟩
    intro e v o l eq
    subst o
    obtain ⟨c,k⟩ := loc _ v
    have w := (ll _ l).1;have t0 := stripeApart a b tw
    apply k;unfold localTo at c w;bv_decide
  have u1 : K ++ L ⊆ stage F := List.append_subset.mpr ⟨st,sl⟩
  have v1 : K ++ L ⊆ F.map val := List.append_subset.mpr ⟨vs,ls⟩
  have one (e) (q : localTo t e) : double t w X Y f u e = project t X f e := by
    have zl : project w Y u e = e := by simp [project,otherNib a b tw q,dot]
    rw [double,zl];bv_decide
  have two (e) (q : nib t e = 0) : double t w X Y f u e = project w Y u e := by
    have zl : project t X f e = e := by simp [project,q,dot]
    rw [double,zl];bv_decide
  have pure (e) (q : e ∈ stage F) : singleLane (double t w X Y f u e) := by
    by_cases r : nib t e = 0
    · rw [two _ r];exact stagePure p b n u e q
    rw [one _ ((stageInfo p.fr).2.2.1 _ q t a r)]
    exact stagePure p a m f e q
  have src (e) (q : e ∈ (K ++ L) ++ inputs) : double t w X Y f u e ∈ top P := by
    rcases List.mem_append.mp q with q|q
    · rcases List.mem_append.mp q with q|q
      · rw [one _ (loc _ q).1];exact inc (m1 _ (List.mem_append_left _ q))
      rw [two _ (otherNib b a (Ne.symm tw) (ll _ q).1)]
      exact m2 _ (List.mem_append_left _ q)
    by_cases r : nib t e = 0
    · rw [two _ r];exact m2 _ (List.mem_append_right _ q)
    rw [one _ ((stageInfo p.fr).2.2.1 _ ((stageInfo p.fr).1 q) t a r)]
    exact inc (m1 _ (List.mem_append_right _ q))
  obtain ⟨R,e,w,o,k⟩ := skipStage p p.ok.1 (List.Subset.refl _) (doubleAdd t w X Y f u) pure u1 j src
  have extra : K ++ L ⊆ (F.filter (fun g => (K ++ L).contains (val g))).map val := by
    intro x z
    obtain ⟨j,a,rfl⟩ := List.mem_map.mp (v1 z)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨a,List.contains_iff_mem.mpr z⟩)
  have := subLen nd1 extra;rw [List.length_map,List.length_append] at this
  exact ⟨f,u,h,d,R,e,w (inc x1),w y1,fun _ q => o _ ((stageInfo p.fr).2.1 q) q,by unfold kept;omega⟩
end Bridge

end
end MC.Cut.Strip.Fold
