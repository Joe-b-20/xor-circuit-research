import RelayMenu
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
theorem stagePure (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (f : Nib) (x) (m : x ∈ stage F) : singleLane (project t T f x) := by
  have q := (stageInfo p.fr).2.2.1 _ m
  by_cases h : nib t x = 0
  · rw [project,h,if_neg (by simp [dot])]
    by_cases z : x = 0
    · rw [z];decide
    obtain ⟨i,u,v⟩ := Lens.someLane z
    exact laneOf u (q _ u v)
  have d := q _ s h
  apply laneOf s
  unfold project localTo at *
  split <;> bv_decide

theorem emptyBuild : Build [] ⟨[],fun _ => []⟩ :=
  ⟨rfl,True.intro,rfl,List.Subset.refl _,fun _ _ => True.intro⟩

theorem menuClosed (p : Valid F) (s : t ∈ positions) (m : T ∈ stage F)
    (Z : BitVec 16) (h : closed (book F t) Z) : member Z (nib t T) := by
  obtain ⟨a,k⟩ := closedData Z (book F t) h
  let V := fun z => z ∈ stage F → member Z (nib t z) = true
  have start : ∀ y ∈ inputs, Leads F y T → V y := fun y u _ _ =>
    a _ (List.contains_iff_mem.mp (atomFact t s _ (List.mem_cons_of_mem _ u)))
  have step : ∀ g ∈ F, V g.1 → V g.2 → V (val g) := by
    intro g y l r z
    obtain ⟨c,b⟩ := (stageInfo p.fr).2.2.2.1 g y z
    have v : member (book F t) (nib t (val g)) := by
      by_cases e : nib t (val g) = 0
      · rw [e];exact List.all_eq_true.mp (fixes t s F p) 0 (by decide)
      rw [index,spreadEq s ((stageInfo p.fr).2.2.1 _ z t s e)]
      exact List.mem_cons_of_mem _ z
    rw [show nib t (val g) = nib t g.1 ^^^ nib t g.2 from nibXor t g.1 g.2] at v ⊢
    exact k _ _ (l c) (r b) v
  have e : member Z (nib t T) := ancestors (P:=V) p.ok.1 start step ((stageInfo p.fr).2.1 m) m
  exact e

/-- Select a few stage values whose projected images can be supplied
together with all projected inputs and T, at no net extra stage cost. -/
theorem flexible (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (m : T ∈ stage F) (nz : T ≠ 0) :
    ∃ f : Nib, dot f (nib t T) ∧ globalCost false f = 5 ∧
    ∃ K : Word, K.Nodup ∧ K ⊆ stage F ∧ K ⊆ F.map val ∧
    (∀ x ∈ K, localTo t x ∧ x ≠ 0) ∧
    ∀ P, Build [] P → ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ T ∈ top Q ∧
       (∀ x ∈ K ++ inputs, project t T f x ∈ top Q) ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + K.length := by
  have n : nib t T ≠ 0 := by
    intro z
    have y := MC.Cut.extract t s T 0 (z.trans (nib0 t).symm)
    exact nz (by simpa [show T &&& stripe t = T from l] using y)
  have h : member (book F t) (nib t T) := by
    rw [index,spreadEq s l];exact List.mem_cons_of_mem _ m
  have a : (menus (nib t T)).any (fun L => L.all (member (book F t))) := by
    rcases menuTable _ (fixes t s F p) _ h n with q|q|q
    · exact q
    · have z : ∀ D : BitVec 16, ∀ u : Nib, ¬member (dropNib D u) u := by native_decide
      exact (z _ _ (menuClosed p s m _ q)).elim
    have z : ∀ u : Nib, member 0x117 u → menus u = [[]] := by decide
    rw [z _ (menuClosed p s m _ q)];rfl
  obtain ⟨L,u,e⟩ := List.any_eq_true.mp a
  obtain ⟨nd,b,f,d,g,w,v,i,c⟩ := recipes t s _ n L u
  let K := L.map (Replay.spread t)
  have exc (x) (q : x ∈ K) : x ∉ (0:Mask)::inputs := by
    have := List.all_eq_true.mp b x q
    simpa using this
  have st : K ⊆ stage F := by
    intro x y
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp y
    exact (List.mem_cons.mp ((index _ _ _).mp (List.all_eq_true.mp e _ j))).resolve_left
      (fun a => exc _ y (List.mem_cons.mpr (.inl a)))
  have vs : K ⊆ F.map val := by
    intro x y
    exact (List.mem_append.mp ((stageInfo p.fr).2.1 (st y))).resolve_right
      (fun z => exc x y (List.mem_cons_of_mem _ z))
  rw [spreadEq s l] at v i
  refine ⟨f,d,g,K,nd,st,vs,?_,?_⟩
  · intro x y
    obtain ⟨r,j,rfl⟩ := List.mem_map.mp y
    exact ⟨(show ∀ i ∈ positions, ∀ r : Nib, localTo i (Replay.spread i r) by
      unfold localTo;native_decide) t s r,fun z => exc _ y (List.mem_cons.mpr (.inl z))⟩
  intro P hp
  have sub : (0:Mask)::inputs ⊆ top P := fun _ h => List.mem_cons.mpr
    ((List.mem_cons.mp h).imp_right fun k => (stageInfo hp.fr).1 k)
  obtain ⟨Q,d0,grow,all,cap⟩ := runList hp sub w
  refine ⟨Q,d0,grow,all (List.contains_iff_mem.mp v),?_,by unfold K;omega⟩
  exact fun _ y => all (List.contains_iff_mem.mp (List.all_eq_true.mp i _ y))

theorem pickMenu (p : Valid F) (s : t ∈ positions) (l : localTo t T)
    (m : T ∈ stage F) (nz : T ≠ 0) :
    ∃ f : Nib, dot f (nib t T) ∧ globalCost false f = 5 ∧
    ∃ K : Word, K.Nodup ∧ K ⊆ stage F ∧ K ⊆ F.map val ∧
    ∃ P, Build [] P ∧ T ∈ top P ∧
       (∀ x ∈ K ++ inputs, project t T f x ∈ top P) ∧ Bundle.totalCost P ≤ K.length := by
  obtain ⟨f,d,g,K,nd,st,vs,_,r⟩ := flexible p s l m nz
  obtain ⟨P,b,_,u,v,c⟩ := r _ emptyBuild
  have z : Bundle.totalCost (⟨[],fun _ => []⟩ : Bundle.Plan) = 0 := by decide
  exact ⟨f,d,g,K,nd,st,vs,P,b,u,v,by omega⟩

end
end MC.Cut.Strip.Fold
