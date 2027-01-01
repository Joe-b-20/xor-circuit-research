import ReplayStage
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

/-- Last shared gates in the direction of computation. -/
def outgoing (F : List Gate) (h : Gate) :=
  ∃ g ∈ Routes.shared F, Child h g

def tips (F : List Gate) :=
  (Routes.shared F).filter fun h => decide (¬outgoing F h)

def inside (F : List Gate) (x : Mask) :=
  ∃ h ∈ Routes.shared F, val h = x ∧ outgoing F h

def limits (F : List Gate) (T : Mask) :=
  (tips F).map (fun h => val h ^^^ T)

/-- Count both ends of a family of paths by injecting all nonroots
into all nonterminal vertices. No chosen path ordering is needed. -/
theorem endCount (q : Exact F T r) : (tips F).length ≤ (Flow.starts F).length := by
  let L := Routes.shared F
  let M := L.filter fun g => decide (touches F g)
  have ex (g) : ∃ h, g ∈ M → h ∈ L ∧ Child h g := by
    by_cases m : g ∈ M
    · obtain ⟨h,a,b,c⟩ := of_decide_eq_true (List.mem_filter.mp m).2
      exact ⟨h,fun _ => ⟨sharedMem.mpr ⟨a,b⟩,c⟩⟩
    exact ⟨g,fun u => (m u).elim⟩
  let f := fun g => Classical.choose (ex g)
  have spec (g) (u : g ∈ M) : f g ∈ L ∧ Child (f g) g :=
    Classical.choose_spec (ex g) u
  have nd : L.Nodup := (gatesND q.valid.fr).filter _
  have free : (M.map f ++ tips F).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND (nd.filter _) ?_,nd.filter _,?_⟩
    · intro g m k n e
      obtain ⟨a,b⟩ := sharedMem.mp (spec g m).1
      obtain ⟨u,v⟩ := sharedMem.mp (List.mem_filter.mp m).1
      obtain ⟨w,z⟩ := sharedMem.mp (List.mem_filter.mp n).1
      exact lines q _ a b _ u v (spec g m).2 _ w z (e.symm ▸ (spec k n).2)
    intro h m k n a
    subst k
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
    exact of_decide_eq_true (List.mem_filter.mp n).2 ⟨g,(List.mem_filter.mp u).1,(spec g u).2⟩
  have l : M.map f ++ tips F ⊆ L := by
    intro h n
    rcases List.mem_append.mp n with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      exact (spec g u).1
    exact (List.mem_filter.mp m).1
  have a := subLen free l
  rw [List.length_append,List.length_map] at a
  have b : M.length + (Flow.starts F).length = L.length := by
    unfold M Flow.starts
    change (L.filter _).length + (L.filter _).length = L.length
    clear a l free spec nd
    generalize L = S
    induction S with
    | nil => rfl
    | cons g S ih =>
      by_cases c : touches F g <;> simp [c] at ih ⊢ <;> omega
  omega

theorem atMostTwo (q : Exact F T r) (l : TreeLaw F T h k) :
    (limits F T).length ≤ 2 := by
  rw [limits,List.length_map]
  exact Nat.le_trans (endCount q) (fewRoots q l)

end
end MC.Cut.Strip.Replay
