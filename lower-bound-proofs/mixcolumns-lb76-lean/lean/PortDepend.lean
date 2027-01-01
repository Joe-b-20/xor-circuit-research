import SpillLine
import ObstructSpan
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
variable {M : Mask}

theorem portMixed (p : Least F) (w : Window B M) (e : (erased F B M).length = 0)
    (v : port F B y) (d : y &&& M ≠ y) :
    ∃ g ∈ carriers F B M, val g = y := by
  obtain ⟨src,g,m,l⟩ := v
  have n : Core.live F M g := by
    apply Classical.byContradiction;intro no
    have h : g ∈ erased F B M := List.mem_filter.mpr ⟨m,by simp [no]⟩
    exact Nat.not_lt_of_ge (Nat.le_of_eq e) (List.length_pos_of_mem h)
  obtain ⟨x1,x2,_⟩ := of_decide_eq_true n
  have u : y &&& M ≠ 0 := by rcases l with rfl|rfl;exact x1;exact x2
  have q0 : y ∉ 0 :: stage F := fun j => d ((stageProject p.valid w j).resolve_left u)
  obtain ⟨i,im,rfl,c⟩ := sharedSource p B y src ⟨g,m,l⟩ q0
  exact ⟨i,mix im c u d,rfl⟩

/-- If projection erases no exclusive gate, every nonlocal active port
    must itself participate in an exterior linear dependence. -/
theorem portDependent (p : Least F) (w : Window B M) (e : (erased F B M).length = 0)
    (v : port F B y) (d : y &&& M ≠ y) :
    ∃ g ∈ carriers F B M, val g = y ∧ ext M g ∈ sums (otherParts F B M g) := by
  obtain ⟨g,j,rfl⟩ := portMixed p w e v d
  refine ⟨g,j,rfl,?_⟩
  let V := fun x : Mask => x &&& ~~~M ∈ sums (otherParts F B M g)
  have zero : V 0 := by unfold V;rw [show (0 : Mask) &&& ~~~M = 0 by bv_decide];exact Innovations.zero _
  have closed {x y : Mask} (a : V x) (b : V y) : V (x ^^^ y) := by
    unfold V at *
    rw [show (x ^^^ y) &&& ~~~M = (x &&& ~~~M) ^^^ (y &&& ~~~M) by bv_decide]
    exact Innovations.add a b
  have inside (x : Mask) (k : x &&& M = x) : V x := by
    unfold V
    rw [show x &&& ~~~M = 0 by bv_decide]
    exact Innovations.zero _
  apply sourceClosed zero (fun a b => closed a b) ⟨p.valid.ok,p.shortest⟩ v
  · intro z q ne
    by_cases l : z &&& M = z
    · exact inside z l
    obtain ⟨h,t,rfl⟩ := portMixed p w e q l
    have diff : h ≠ g := fun eq => ne (congrArg val eq)
    exact MC.Reverse.memberSum (List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨t,by simp [diff]⟩,rfl⟩)
  exact fun z t => inside z (w.outputs z t)
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
