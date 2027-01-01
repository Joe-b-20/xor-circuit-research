import Displace
import ChainAll
import TripleShape
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

/-- A nonempty overlap contains a gate whose two parents are stage values.
    That gate does not create an altered live payment. -/
theorem rootsFree (p : Valid F) (w : Window B M) (n : 0 < bridges F B) :
    (altered F B M).length < bridges F B := by
  have u := acrossRun p B
  unfold altered bridges at *
  generalize F.filter (across F whole B) = G at *
  have z : ∃ j ∈ G, j.1 ∈ stage F ∧ j.2 ∈ stage F := by
    clear w
    induction G with
    | nil => simp at n
    | cons g G ih =>
      obtain ⟨l,r,w⟩ := u
      cases G with
      | nil => exact ⟨g,List.mem_cons_self,l,r⟩
      | cons h G =>
        obtain ⟨j,m,d⟩ := ih (by simp) w
        exact ⟨j,List.mem_cons_of_mem _ m,d⟩
  obtain ⟨g,m,a,b⟩ := z
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨g,m,fun h => inactiveStage p w a b (Bool.and_eq_true_iff.mp h).1⟩

theorem fixedSources (p : Least F) (w : Window B M) (e : (erased F B M).length = 0)
    (y : Mask) (a : port F B y) (m : y ∈ 0 :: stage F) : y &&& M = y := by
  apply (stageProject p.valid w m).resolve_left
  intro z
  obtain ⟨_,g,t,v⟩ := a
  have u : ¬live F M g := by
    intro l
    obtain ⟨h,k,_⟩ := of_decide_eq_true l
    rcases v with rfl|rfl
    · exact h z
    exact k z
  have r : g ∈ erased F B M := List.mem_filter.mpr ⟨t,by simp [u]⟩
  have := List.length_pos_of_mem r
  omega

/-- All choices of the selected group and of its covering stripes are allowed.
    Two shared physical gates cannot carry a foreign signal into the group. -/
theorem twoLocal (p : Least F) (w : Window B M) (cap : bridges F B ≤ 2)
    (r : reaches F B x) (n : x ∉ stage F) : x &&& M = x := by
  apply Classical.byContradiction;intro d
  obtain ⟨g,m,c,t⟩ := findPaid p w r n d
  have z : 0 < bridges F B := List.length_pos_of_mem (List.mem_filter.mpr ⟨m,c⟩)
  have u := rootsFree p.valid w z
  have j := displace p w r n d
  have no := fixedSources p w (by omega)
  have k : ¬(g.1 ∈ stage F ∧ g.2 ∈ stage F) := fun a => inactiveStage p.valid w a.1 a.2 t
  have v := chainAllLocal p cap w m c k no
  have arg (y) (a : y = g.1 ∨ y = g.2) (e : y &&& M ≠ 0) : y &&& M = y := by
    by_cases o : y ∈ stage F
    · exact (stageProject p.valid w (List.mem_cons_of_mem _ o)).resolve_left e
    obtain ⟨h,i,q,l,_⟩ := acrossParent p.valid m c a o
    rw [←q];exact v h i l
  obtain ⟨l,y,h⟩ := of_decide_eq_true t
  exact h.elim (fun q => q (arg _ (.inl rfl) l)) (fun q => q (arg _ (.inr rfl) y))

theorem twoWindows (p : Least F) (w : Window B M) (z : Window (complement B) X)
    (cap : bridges F B ≤ 2) (a : across F whole B g) :
    val g &&& (M &&& X) = val g := by
  obtain ⟨n,h,y⟩ := acrossIff.mp a
  have eq : bridges F (complement B) = bridges F B := by
    have u := splitAll p B
    have v := splitAll p (complement B)
    rw [show complement (complement B) = B by funext i;simp [complement]] at v
    omega
  rw [←BitVec.and_assoc,twoLocal p w cap h n,twoLocal p z (by omega) y n]
#print axioms twoLocal
#print axioms twoWindows
end
end MC.Cut.Strip.Fold.Triad.Core
