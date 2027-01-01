import TwinCover
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
theorem ten (p : Valid F) (ij : Triple.Pair i j) (q : Band F i j X)
    (nf : ¬Forked F i) (w : Bridge.Uniform F j i Y) :
    10 ≤ (F.filter Triple.helper).length := by
  apply Nat.le_of_not_gt
  intro lo
  obtain ⟨g,f,l,r⟩ := mutualBoth p (by omega)
  obtain ⟨k,b,u,v⟩ := avoid p ij (g:=g) ⟨f,l,r⟩
  obtain ⟨t,a,H,e,h⟩ := clearOne p ij q nf
  have right := five (t:=k) (a:=b) (pr:=False) (H:=[]) p (flip ij)
    (show Bridge.Uniform F i j X from ⟨q.pos,q.lane,q.st,q.ne,q.imports⟩) (fun z => z.elim)
  have left := five (pr:=True) p ij w (fun _ => e)
  let L := F.filter (bill F i j t a True)
  let R := F.filter (bill F j i k b False)
  have nd : (g::(L ++ R)).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr
      ⟨(gatesND p.fr).filter _,(gatesND p.fr).filter _,?_⟩⟩
    · intro m
      rcases List.mem_append.mp m with z|z
      · exact u t a (List.mem_filter.mp z).2
      exact v (List.mem_filter.mp z).2
    intro x m y n z
    subst y
    obtain ⟨d,m⟩ := List.mem_filter.mp m
    exact splitBills p ij d m (List.mem_filter.mp n).2
  have inc : g::(L ++ R) ⊆ F.filter Triple.helper := by
    intro x m
    rcases List.mem_cons.mp m with rfl|z
    · exact List.mem_filter.mpr ⟨f,(pickedFacts (.inl rfl) l).1⟩
    rcases List.mem_append.mp z with z|z
    · obtain ⟨m,c⟩ := List.mem_filter.mp z
      exact List.mem_filter.mpr ⟨m,(facts c).1⟩
    obtain ⟨m,c⟩ := List.mem_filter.mp z
    exact List.mem_filter.mpr ⟨m,(facts c).1⟩
  have amt := subLen nd inc
  rw [List.length_cons,List.length_append] at amt
  unfold L R at amt
  rw [List.length_nil] at right
  omega

theorem noUniform (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95)
    (ij : Triple.Pair i j) (u : i ∉ branchBlocks F)
    (q : Bridge.Uniform F j k Y) : False := by
  obtain ⟨g,h,_⟩ := mutual95 p l c
  have e := ((importStripe p.valid h (flip ij)).2.2 _ _ q).1
  subst k
  obtain ⟨X,b,n,_⟩ := forceBand p l c ij u
  have := ten p.valid ij b n q
  have := globalNine p l c
  omega

theorem fork95 (p : Core.Least F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    (0 ∈ branchBlocks F ∧ ∀ k Y, ¬Bridge.Uniform F 0 k Y) ∨
    (3 ∈ branchBlocks F ∧ ∀ k Y, ¬Bridge.Uniform F 3 k Y) := by
  by_cases v : 0 ∈ branchBlocks F
  · have u : 3 ∉ branchBlocks F := by
      intro a
      have := (at95 p.valid l c).2.1
      have := subLen (xs:=[0,3]) (ys:=branchBlocks F) (by decide) (by simp [v,a])
      simp at this;omega
    exact .inl ⟨v,fun _ _ => noUniform p l c (.inr ⟨rfl,rfl⟩) u⟩
  have q : ∀ k Y, ¬Bridge.Uniform F 3 k Y := fun _ _ => noUniform p l c (.inl ⟨rfl,rfl⟩) v
  refine .inr ⟨?_,q⟩
  apply Classical.byContradiction
  intro u
  obtain ⟨X,b,_⟩ := forceBand p l c (.inr ⟨rfl,rfl⟩) u
  exact q _ X ⟨b.pos,b.lane,b.st,b.ne,b.imports⟩
#print axioms ten
#print axioms fork95
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
