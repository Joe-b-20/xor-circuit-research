import ParallelPrice
import RippleDirect
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Portfolio
abbrev Schedule := Nat → List Gate
def base : Word := 0 :: inputs
def pool (T : List Nat) (U : Schedule) := distinctNew base ((T.flatMap U).map val)
def mass (T : List Nat) (U : Schedule) := (T.flatMap U).length
def Ok (T : List Nat) (τ : Nat → Word) (U : Schedule) : Prop :=
  ∀ i ∈ T, containsAll base (U i) ∧ τ i ⊆ (U i).map val ++ base
def Cover (T : List Nat) (τ : Nat → Word) : Prop :=
  outputs ⊆ T.flatMap τ ∧ ∀ i ∈ T, τ i ⊆ outputs
structure Optimal (T : List Nat) (τ : Nat → Word) (U : Schedule) : Prop where
  valid : Ok T τ U
  best : ∀ J : List Gate, Computes J → (pool T U).length ≤ J.length
  efficient : ∀ R, Ok T τ R → (pool T R).length ≤ (pool T U).length → mass T U ≤ mass T R
variable {T : List Nat} {τ : Nat → Word} {U : Schedule}

theorem realize (c : Cover T τ) (p : Ok T τ U) :
    ∃ G, Computes G ∧ Fresh G ∧ G.length ≤ (pool T U).length ∧
      G.Sublist (compress base (T.flatMap U)) := by
  have run : ∀ S : List Nat, S ⊆ T → containsAll base (S.flatMap U) := by
    intro S
    induction S with
    | nil => intro;exact True.intro
    | cons i S ih =>
      intro s
      obtain ⟨m,t⟩ := List.cons_subset.mp s
      rw [List.flatMap_cons]
      exact Core.ready (ih t) (Bundle.monoRun (p i m).1 (fun _ v => List.mem_append.mpr (.inr v)))
  let K := T.flatMap U
  have goal : outputs ⊆ (compress base K).map val ++ base := by
    intro x a
    apply keptValues base K
    obtain ⟨i,m,u⟩ := List.mem_flatMap.mp (c.1 a)
    have s : U i ⊆ K := fun _ v => List.mem_flatMap.mpr ⟨i,m,v⟩
    exact List.mem_append.mpr ((List.mem_append.mp ((p i m).2 u)).imp_left (fun v => List.map_subset val s v))
  obtain ⟨G,ok,fr,l,d⟩ := assembleSub (compressOK (run T (List.Subset.refl _))) goal
  refine ⟨G,ok,fr,?_,d⟩
  unfold pool
  rw [←compressMap,List.length_map]
  exact l

theorem inflate (h : Computes G) (c : Cover T τ) :
    Ok T τ (fun _ => G) ∧ (pool T (fun _ => G)).length ≤ G.length := by
  constructor
  · intro i m
    refine ⟨Ripple.fromInputs h.1 (fun _ v => List.mem_cons_of_mem _ v),?_⟩
    intro x v
    exact List.mem_append.mpr ((List.mem_append.mp (h.2 x ((c.2 i m) v))).imp_right
      (fun q => List.mem_cons_of_mem _ q))
  unfold pool
  suffices t : (distinctNew base ((T.flatMap (fun _ => G)).map val)).length ≤ (G.map val).length from by simpa using t
  apply subLen (newSpec _ _).1
  intro x m
  obtain ⟨g,u,e⟩ := List.mem_map.mp (((newSpec _ _).2.1 x).mp m).1
  obtain ⟨i,_,d⟩ := List.mem_flatMap.mp u
  exact List.mem_map.mpr ⟨g,d,e⟩

theorem select (c : Cover T τ) (h : Computes G) : ∃ U, Optimal T τ U := by
  obtain ⟨Y,a,b⟩ := smallest (Ok T τ) (fun U => (pool T U).length) (fun _ => G) (inflate h c).1
  obtain ⟨U,⟨v,e⟩,z⟩ := smallest (fun R => Ok T τ R ∧ (pool T R).length = (pool T Y).length)
    (mass T) Y ⟨a,rfl⟩
  refine ⟨U,v,?_,?_⟩
  · intro J j
    rw [e]
    exact Nat.le_trans (b _ (inflate j c).1) (inflate j c).2
  intro R y l
  exact z R ⟨y,Nat.le_antisymm (e ▸ l) (b R y)⟩

theorem exactValues (c : Cover T τ) (p : Optimal T τ U) :
    ∃ G, Computes G ∧ Fresh G ∧ G.map val = pool T U ∧
      ∀ J, Computes J → G.length ≤ J.length := by
  obtain ⟨G,h,v,l,s⟩ := realize c p.valid
  refine ⟨G,h,v,?_,fun J j => Nat.le_trans l (p.best J j)⟩
  have e := Nat.le_antisymm l (p.best G h)
  unfold pool at *
  rw [←compressMap,List.length_map] at e
  rw [s.eq_of_length e,compressMap]

theorem singles : Cover (List.range 32) (fun i => [row i]) := by
  constructor
  · intro x m
    obtain ⟨i,a,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨i,a,List.mem_singleton.mpr rfl⟩
  intro i a x m
  exact List.mem_map.mpr ⟨i,a,(List.mem_singleton.mp m).symm⟩
end Portfolio
end
end MC.Cut.Strip.Fold.Triad.Core
