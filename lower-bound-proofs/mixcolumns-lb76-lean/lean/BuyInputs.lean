import StrictNullity
import PayPivot
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c f : Gate}
/-- Recompute the projected cut program after buying any missing cut inputs.
    Every exclusive equation killed in this larger pool consumes a purchase. -/
theorem bought (p : Minimum F) (w : Window B M)
    (ok : containsAll (free F B) L)
    (src : ∀ x, port F B x → x &&& M ∈ L.map val ++ free F B) :
    ((remnant F B).filter (fun g =>
      !liveImage (L.map val ++ free F B) (fun x => x &&& M) g)).length ≤ L.length := by
  let D := L.map val ++ free F B
  let f := fun x : Mask => x &&& M
  let K := (remnant F B).filter (liveImage D f)
  let R := K.map (relabel f)
  obtain ⟨run,t⟩ := (residualExact p B).1
  obtain ⟨v,m⟩ := transferImage run (f:=f) (T:=D)
    (fun g n x b a => src x ⟨b,g,n,a⟩) (by intro g _;unfold f val;bv_decide)
  have h : complete F B (R ++ L) := by
    refine ⟨ready ok v,?_⟩
    intro i s b x a
    rw [List.map_append,List.append_assoc]
    rcases List.mem_append.mp (t i s b a) with l|l
    · have y := m _ l
      have u : f x = x := w.outputs _ ⟨i,s,b,a⟩
      rw [u] at y
      exact y
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr l)))
  have z := residual p h
  have n := (newSpec (free F B) ((R ++ L).map val)).2.2
  have y := splitLength F B
  have count := (List.filter_append_perm (liveImage D f) (remnant F B)).length_eq
  rw [List.length_append] at count
  unfold alone cost at z
  rw [List.length_map,List.length_append] at n
  have e : R.length = K.length := List.length_map _
  change K.length + ((remnant F B).filter (fun g => !liveImage D f g)).length =
    (remnant F B).length at count
  change ((remnant F B).filter (fun g => !liveImage D f g)).length ≤ L.length
  omega

def needed (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (carriers F B M).filter (fun g => decide (port F B (val g) ∧ val g &&& M ∉ free F B))

def buyInputs (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (needed F B M).map (fun g => (val g,ext M g))

def lostOnPorts (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (remnant F B).filter (fun g => !liveImage ((buyInputs F B M).map val ++ free F B)
     (fun x => x &&& M) g)

theorem buyAll (p : Least F) (w : Window B M) :
    ∀ x, port F B x → x &&& M ∈ (buyInputs F B M).map val ++ free F B := by
  intro x m
  by_cases v : x &&& M ∈ free F B
  · exact List.mem_append.mpr (.inr v)
  have z : x &&& M ≠ 0 := fun h => v (by rw [h];simp [free])
  have d : x &&& M ≠ x := fun h => v (by rw [h];exact m.1)
  have i : x ∉ 0 :: stage F := fun h => d ((stageProject p.valid w h).resolve_left z)
  obtain ⟨g,t,rfl,c⟩ := sharedSource p B x m.1 m.2 i
  have j : g ∈ needed F B M := List.mem_filter.mpr ⟨mix t c z d,decide_eq_true ⟨m,v⟩⟩
  refine List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨(val g,ext M g),List.mem_map_of_mem j,?_⟩))
  change val g ^^^ ext M g = val g &&& M
  unfold ext;bv_decide

theorem buyReady (a : ∀ g ∈ needed F B M, ext M g ∈ free F B) :
    containsAll (free F B) (buyInputs F B M) := by
  suffices ∀ L : List Gate, L ⊆ needed F B M →
      containsAll (free F B) (L.map (fun g => (val g,ext M g))) from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => intro _;trivial
  | cons g L ih =>
    intro s
    obtain ⟨m,i⟩ := List.cons_subset.mp s
    have u : val g ∈ free F B := (of_decide_eq_true (List.mem_filter.mp m).2).1.1
    exact ⟨List.mem_append.mpr (.inr u),List.mem_append.mpr (.inr (a _ m)),ih i⟩

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
