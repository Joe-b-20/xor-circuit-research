import MergeRoots
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles

theorem traceLeaves (p : Valid F) (cl : I ⊆ F) (init : early F T) (f : forest R I)
    (w : supported T (I.map val ++ R)) (b : balanced T) (st : State T U) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = I.map edge ∧
      early F L ∧ supported D R ∧ balanced D ∧
      (∀ k, single k → subsum (L++D) k = subsum T k) ∧ U ⊆ V ∧ State D V ∧ recorded L V := by
  induction I generalizing T U with
  | nil =>
    exact ⟨[],T,U,rfl,fun _ m => (List.not_mem_nil m).elim,w,b,fun _ _ => rfl,
      List.Subset.refl _,st,fun _ m => (List.not_mem_nil m).elim⟩
  | cons g G ih =>
    obtain ⟨e,a,c,f'⟩ := f
    obtain ⟨m,n⟩ := List.cons_subset.mp cl
    obtain ⟨i1,i2⟩ := earlyStep p g m T init
    obtain ⟨V,r,j,hs⟩ := nextState (val g) (tail g) st
    obtain ⟨L,D,W,d,z,t,v,s,sub,u,l⟩ := ih n i1 f'
      (shrink (val g) (tail g) w (.inr c)) (moveBal b e) hs
    refine ⟨(hit (val g) T,edge g)::L,D,W,?_,i2 _ z,t,v,?_,List.Subset.trans r sub,
      u,recordCons (sub j) l⟩
    · simp only [List.map_cons,d]
    intro k o
    rw [List.cons_append,subsum_cons,s k o,moveSub o (val g) (tail g) T,a]

/-- The decomposition is valid at arbitrary size and with any multiplicity
of the projected roots. Only the real entry labels carry time stamps. -/
theorem walkForest (p : Valid F) (inc : I ⊆ F) (f : forest R I)
    (loc : ∀ {x : Mask}, x ∈ wires F → quiet x ≠ true → x ∈ I.map val ++ R)
    (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = I.map edge ∧
      early F L ∧ supported D R ∧ balanced D ∧
      subsum (L++D) 1 = row 2 ∧ subsum (L++D) 2 = row 10 ∧
      subsum (L++D) 4 = row 18 ∧ subsum (L++D) 8 = row 26 ∧
      [0,1,2,4,8] ⊆ V ∧ State D V ∧ recorded L V := by
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  obtain ⟨b,mb,eb⟩ := List.mem_map.mp (out (show row 10 ∈ primary (col 2) by decide))
  obtain ⟨c,mc,ec⟩ := List.mem_map.mp (out (show row 18 ∈ primary (col 2) by decide))
  obtain ⟨d,md,ed⟩ := List.mem_map.mp (out (show row 26 ∈ primary (col 2) by decide))
  have pair : ∀ g ∈ [a,b,c,d], g.1 ∈ wires F ∧ g.2 ∈ wires F ∧ quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2 := by
    intro g e
    apply fromExit p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  have time (g : Gate) (m : g ∈ exits2 F) {x} (e : val g = x) :
      stamp F g.1 < stamp F x ∧ stamp F g.2 < stamp F x :=
    e ▸ stampEarly p.ok.1 p.fr (List.mem_filter.mp m).1
  have init : early F (tickets a b c d) := by
    have A := time a ma ea
    have B := time b mb eb
    have C := time c mc ec
    have D := time d md ed
    intro i v
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl

    · exact ⟨fun _ => A.1,fun bad => (bad (show (1 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun _ => A.2,fun bad => (bad (show (1 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (1 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (2 : Nib) &&& 1 = 0 by decide)).elim,fun _ => B.1,fun bad => (bad (show (2 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (2 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (2 : Nib) &&& 1 = 0 by decide)).elim,fun _ => B.2,fun bad => (bad (show (2 : Nib) &&& 4 = 0 by decide)).elim,fun bad => (bad (show (2 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (4 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (4 : Nib) &&& 2 = 0 by decide)).elim,fun _ => C.1,fun bad => (bad (show (4 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (4 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (4 : Nib) &&& 2 = 0 by decide)).elim,fun _ => C.2,fun bad => (bad (show (4 : Nib) &&& 8 = 0 by decide)).elim⟩
    · exact ⟨fun bad => (bad (show (8 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 4 = 0 by decide)).elim,fun _ => D.1⟩
    · exact ⟨fun bad => (bad (show (8 : Nib) &&& 1 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 2 = 0 by decide)).elim,fun bad => (bad (show (8 : Nib) &&& 4 = 0 by decide)).elim,fun _ => D.2⟩
  have w : supported (tickets a b c d) (I.map val ++ R) := by
    have t (g : Gate) (u : g ∈ [a,b,c,d]) :
        g.1 ∈ I.map val ++ R ∧
        g.2 ∈ I.map val ++ R := by
      obtain ⟨r,s,e,i,_⟩ := pair _ u
      exact ⟨loc r e,loc s i⟩
    intro q h
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (t a (by simp)).1
    · exact (t a (by simp)).2
    · exact (t b (by simp)).1
    · exact (t b (by simp)).2
    · exact (t c (by simp)).1
    · exact (t c (by simp)).2
    · exact (t d (by simp)).1
    exact (t d (by simp)).2
  have bal : balanced (tickets a b c d) := by
    intro x
    have e (g : Gate) (u : g ∈ [a,b,c,d]) := (pair g u).2.2.2.2
    simp only [tickets,observe,e a (by simp),e b (by simp),e c (by simp),e d (by simp)]
    bv_decide
  have st : State (tickets a b c d) [0,1,2,4,8] := by
    refine ⟨.start,List.mem_cons_self,?_⟩
    change [1,1,2,2,4,4,8,8] ⊆ ([0,1,2,4,8] : List Nib)
    decide
  obtain ⟨L,D,V,u,v,q,j,s,r,t,l⟩ := traceLeaves p inc
    init f w bal st
  refine ⟨L,D,V,u,v,q,j,?_,?_,?_,?_,r,t,l⟩
  all_goals rw [s _ (by unfold single;decide)]
  · rw [←ea];simp [tickets,subsum,val]
  · rw [←eb];simp [tickets,subsum,val]
  · rw [←ec];simp [tickets,subsum,val]
  · rw [←ed];simp [tickets,subsum,val]

theorem beforeRoots (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = labels F ∧
      early F L ∧ supported D (base F) ∧ balanced D ∧
      subsum (L++D) 1 = row 2 ∧ subsum (L++D) 2 = row 10 ∧
      subsum (L++D) 4 = row 18 ∧ subsum (L++D) 8 = row 26 ∧
      [0,1,2,4,8] ⊆ V ∧ State D V ∧ recorded L V := by
  exact walkForest p (I:=F.filter incoming) (fun _ m => (List.mem_filter.mp m).1)
    (circuitForest p.ok.1 (List.Subset.refl (base F))) (fun h t => locate h t) out

theorem allTraces (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = labels F ∧
      early F L ∧ D.length = over F ∧ (∀ a ∈ D, link (base F) a.2) ∧
      subsum (L++D) 1 = row 2 ∧ subsum (L++D) 2 = row 10 ∧
      subsum (L++D) 4 = row 18 ∧ subsum (L++D) 8 = row 26 ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  obtain ⟨L,T,V,u,v,w,b,a,c,d,e,r,t,l⟩ := beforeRoots p out
  obtain ⟨D,W,f,g,h,i,j,k⟩ := finishRoots w b t
  have same (s : Nib) (o : single s) : subsum (L++D) s = subsum (L++T) s := by
    have h' := h s o
    clear a c d e u v l
    induction L with
    | nil => exact h'
    | cons x L ih => cases x;rw [List.cons_append,List.cons_append,subsum_cons,subsum_cons,ih]
  refine ⟨L,D,W,u,v,f,g,?_,?_,?_,?_,List.Subset.trans r i,j,List.Subset.trans l i,k⟩
  all_goals rw [same _ (by unfold single;decide)];assumption
end MC.Cut.Strip.Fold.Triad.Exterior
