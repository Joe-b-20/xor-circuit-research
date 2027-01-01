import DoublePairCost
import PortalClose
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}

def DoubleShape (F : List Gate) :=
  (∃ r ∈ affected F, Bridge.Triangle F r) ∨
  (∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
    (∃ X, Uniform F r 7 X) ∧ DoubleEntry F s ∧ RankEdit.Pair.survivors F)

def Shape76 (F : List Gate) :=
  DoubleShape F ∨
  ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
    ExactSaving F r 2 ∧ ExactSaving F s 4 ∧ ¬Drop.Light F s ∧
    ∃ t X, Fold.Band F r t X ∧
      (t = 7 ∨ ∃ a ∈ arrivals F s, Portals.signal F a ∉ stage F ∨ localTo 7 (Portals.signal F a))

theorem covPair (p : Valid F) (two : (affected F).length = 2)
    (a : r ∈ affected F) (b : s ∈ affected F) (ne : r ≠ s) :
    ∀ j, ∀ c ∈ arrivals F j, j = r ∨ j = s := by
  intro j c m
  have h := affectedOf p m
  by_cases eq : j = r
  · exact .inl eq
  by_cases w : j = s
  · exact .inr w
  have z : 3 ≤ (affected F).length := subLen (xs:=[j,r,s]) (by simp [eq,w,ne])
    (by intro n u;simp at u;rcases u with rfl|rfl|rfl <;> assumption)
  omega

theorem mix (p : Valid F) (l : F.length ≤ 77) (a : r ∈ affected F) (b : s ∈ affected F)
    (ne : r ≠ s) (cov : ∀ j, ∀ c ∈ arrivals F j, j = r ∨ j = s)
    (u : Uniform F r t X) (d : DoubleEntry F s) : DoubleShape F := by
  have ind := RankEdit.Pair.rank77 p l
  obtain ⟨c,m⟩ := Bridge.entryAt p a
  have e := Drop.lightSide historical.cost p ind l u ⟨_,m⟩ cov (.inl d)
  subst t
  refine .inr ⟨r,a,s,b,ne,⟨_,u⟩,d,?_⟩
  have fx : Foreign F X := (u.imports _ m) ▸ RankEdit.Pair.stageForeign p m
      ((u.imports _ m).symm ▸ u.st)
  obtain ⟨g,h,_⟩ := d
  have mg : g ∈ arrivals F s := by simp [h]
  refine .inl ⟨X,s,g,mg,RankEdit.Pair.doubleShape p ind u.st fx mg ?_⟩
  intro j v mv
  rcases cov _ _ mv with k|k
  · exact .inr (u.imports _ (k ▸ mv))
  exact .inl (List.mem_singleton.mp (h ▸ (show v ∈ arrivals F s from k ▸ mv)))

theorem doubleLight (p : Valid F) (l : F.length ≤ 77) (two : (affected F).length = 2)
    (a : r ∈ affected F) (b : s ∈ affected F) (ne : r ≠ s)
    (lr : Drop.Light F r) (ls : Drop.Light F s) : DoubleShape F := by
  have cov := covPair p two a b ne
  rcases lr with d|⟨t,X,u⟩|tri
  · rcases ls with h|⟨w,Y,v⟩|tri
    · exact (noDoubles p l cov d h).elim
    · exact mix p l b a ne.symm (covPair p two b a ne.symm) v d
    exact .inl ⟨_,b,tri⟩
  · rcases ls with h|⟨w,Y,v⟩|tri
    · exact mix p l a b ne cov u h
    · apply (RankEdit.Pair.noUniformPair p (RankEdit.Pair.rank77 p l) u.st v.st _).elim
      intro j k m
      rcases cov _ _ m with e|e
      · exact .inl (u.imports _ (e ▸ m))
      exact .inr (v.imports _ (e ▸ m))
    exact .inl ⟨_,b,tri⟩
  exact .inl ⟨_,a,tri⟩

theorem dual94 (p : Valid F) (l : F.length ≤ 77) (c : routedCost F = 94)
    (two : (affected F).length = 2) (br : (branchBlocks F).length = 2) : DoubleShape F := by
  have pick : ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s := by
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    match h : affected F with
    | [] | [_] | _::_::_::_ => simp [h] at two
    | [r,s] => exact ⟨r,by simp,s,by simp,by simpa [h] using nd⟩
  obtain ⟨r,a,s,b,ne⟩ := pick
  have w := branch94 p l c two br
  exact doubleLight p l two a b ne (w _ a).2.2.1 (w _ b).2.2.1

theorem refine76 (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 94) : Shape76 F := by
  obtain ⟨_,two,_,_⟩ := (Drop.boundary76 history94 p l).resolve_left (by omega)
  obtain ⟨_,_,r,a,s,b,ne,w⟩ := tight76 p l c
  rcases w with ⟨u,v,nl⟩|⟨_,_,f,g⟩
  · have plain : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
      intro y
      have m : r ∈ branchBlocks F := List.mem_filter.mpr ⟨a,decide_eq_true y⟩
      have := u.2 _ (Beyond.branchCredit p m);omega
    obtain ⟨_,n,X,st,nz,im⟩ := Fold.straightOf p r plain
    obtain ⟨t,tp,loc⟩ := laneStage p st nz
    have band : Fold.Band F r t X := ⟨tp,loc,st,nz,n,im⟩
    refine .inr ⟨_,a,_,b,ne,u,v,nl,t,X,band,?_⟩
    by_cases eq : t = 7
    · exact .inl eq
    right
    apply Classical.byContradiction;intro h
    have z := PortalFour.pureOrdinary p band eq (covPair p two a b ne) b v.2 nl
      (fun k m _ o => h ⟨k,m,.inr o⟩)
      (fun k m => Classical.byContradiction fun e => h ⟨k,m,.inl e⟩)
    omega
  exact .inl (doubleLight p (by omega) two a b ne f g)
end
end MC.Cut.Strip.Fold.Triad.Both
