import TrailSpine
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {P : Bundle.Plan} {I J : Word} {b : Gate → Gate} {f : Nat → Gate → Gate}

def Takes (x : Mask) (g : Gate) := x = g.1 ∨ x = g.2
def change (x : Mask) (b : Gate → Gate) (g : Gate) := if Takes x g then b g else g
def prune (x : Mask) (b : Gate → Gate) (G : List Gate) :=
  (G.filter fun g => val g != x).map (change x b)
def reduced (P : Bundle.Plan) (x : Mask) (f : Nat → Gate → Gate) : Bundle.Plan :=
  ⟨P.root,fun i => prune x (f i) (P.run i)⟩

def Rewrites (I : Word) (G : List Gate) (x : Mask) (b : Gate → Gate) :=
  ∀ g ∈ G, Takes x g → val (b g) = val g ∧ (b g).1 ∈ I ∧ (b g).2 ∈ I ∧ (b g).1 ≠ x ∧ (b g).2 ≠ x

def Except (x : Mask) (I J : Word) := ∀ y ∈ I, y ≠ x → y ∈ J

theorem leftOver (e : Rewrites I G x b) :
    Except x (G.map val) ((prune x b G).map val) := by
  intro y m v
  obtain ⟨g,s,rfl⟩ := List.mem_map.mp m
  have l : g ∈ G.filter (fun g => val g != x) := List.mem_filter.mpr ⟨s,bne_iff_ne.mpr v⟩
  refine List.mem_map.mpr ⟨_,List.mem_map_of_mem l,?_⟩
  rw [change];split
  next u => exact (e _ s u).1
  rfl

theorem pruneRun (w : containsAll I G) (e : Rewrites I G x b)
    (v : Except x I J) :
    containsAll J (prune x b G) := by
  induction G with
  | nil => trivial
  | cons g G ih =>
    have y : Rewrites I G x b := fun k m => e _ (List.mem_cons_of_mem _ m)
    have h := ih w.2.2 y
    have u : Except x (G.map val ++ I) ((prune x b G).map val ++ J) := by
      intro a m n
      exact List.mem_append.mpr ((List.mem_append.mp m).imp
        (fun z => leftOver y _ z n) (fun z => v _ z n))
    rw [prune,List.filter_cons];split
    · rw [List.map_cons,change];split
      next s =>
        obtain ⟨_,a,c,l,r⟩ := e _ List.mem_cons_self s
        exact ⟨List.mem_append_right _ (v _ a l),List.mem_append_right _ (v _ c r),h⟩
      next s =>
        exact ⟨u _ w.1 (fun d => s (.inl d.symm)),u _ w.2.1 (fun d => s (.inr d.symm)),h⟩
    exact h

def RewritePlan (P : Bundle.Plan) (x : Mask) (f : Nat → Gate → Gate) :=
  ∀ i ∈ positions, Rewrites (Bundle.supply P i) (P.run i) x (f i)

theorem keepSupply (e : RewritePlan P x f) (_s : i ∈ positions) :
    Except x (Bundle.supply P i) (Bundle.supply (reduced P x f) i) := by
  intro y m n
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  apply List.mem_cons_of_mem
  rcases List.mem_append.mp m with m|m
  · exact List.mem_append_left _ m
  apply List.mem_append_right
  rw [Bundle.carry] at m;split at m
  next d =>
    rw [Bundle.carry,if_pos d]
    obtain ⟨v,f⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp v).imp_left
      (fun a => leftOver (e _ (prevPlain d).2) _ a n)),f⟩
  contradiction

theorem reduceValid (p : Bundle.Valid P) (e : RewritePlan P x f)
    (n : ∀ i ∈ positions, x ∉ primary (col i)) :
    Bundle.Valid (reduced P x f) := by
  refine ⟨p.wf,p.fr,fun i s => pruneRun (p.ready _ s) (e i s) (keepSupply e s),?_⟩
  intro i s y w
  have t : y ≠ x := by intro d;subst y;exact n i s w
  exact List.mem_append.mpr ((List.mem_append.mp (p.out i s w)).imp
    (fun m => leftOver (e i s) _ m t) (fun m => keepSupply e s _ m t))

end
end MC.Cut.Strip.Trail
