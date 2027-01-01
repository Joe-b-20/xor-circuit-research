import PortalsBit
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem prefixSubset (q : Good F c) : sources F c ⊆ preLoss F c := by
  intro a m
  obtain ⟨u,l⟩ := List.mem_filter.mp m
  obtain ⟨e,y⟩ := of_decide_eq_true l
  exact List.mem_filter.mpr ⟨u,decide_eq_true ⟨e.1,lostEntry q.ok y⟩⟩

theorem atFork (q : Good F c) (v : routedCost F ≤ 91) (w : ForkAt F c.t (tip c)) :
    (preLoss F c).length ≤ (ends F c).length ∧
    ∀ y ∈ laterLoss F c, Sends F c.t (tip c) y := by
  obtain ⟨_,x,y,m,n,d⟩ := w
  have a := q.skipped m
  have b := q.skipped n
  have l : [x,y] ⊆ laterLoss F c := by simp [a,b]
  have nd : [x,y].Nodup := by simp [d]
  have z := subLen nd l
  rw [List.length_cons,List.length_cons,List.length_nil] at z
  have := q.price;have := q.bridgesBound;have := q.bound
  refine ⟨by omega,?_⟩
  intro h u
  by_cases s : h ∈ [x,y]
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl <;> assumption
  have k := subLen (List.nodup_cons.mpr ⟨s,nd⟩) (List.cons_subset.mpr ⟨u,l⟩)
  simp only [List.length_cons,List.length_nil] at k;omega

theorem singlePrefix (q : Good F c) (v : routedCost F ≤ 91) (w : ForkAt F c.t (tip c))
    (e : a ∈ preLoss F c) :
    Lens.entry F c.t a.1 a.2 := by
  have l := (atFork q v w).1
  have k := endCount q
  have y : a ∈ sources F c := by
    apply Classical.byContradiction;intro d
    have z := subLen (List.nodup_cons.mpr ⟨d,(slotsDistinct q.ok).filter _⟩)
      (List.cons_subset.mpr ⟨e,prefixSubset q⟩)
    rw [List.length_cons] at z;omega
  exact (of_decide_eq_true (List.mem_filter.mp y).2).2

theorem childBack (q : Good F c) (u : a.1 ∈ usesAt F a.2) (y : a.2 ∈ Trail.back F c a.1) (s : Sends F t a b') :
    b'.2 ∈ Trail.back F c b'.1 := by
  have m := s.1;rw [q.decomp b'.1] at m
  apply (List.mem_append.mp m).resolve_right
  intro n
  have e : a.1 = b'.1 := by
    have h := placeLe F (val a.2) b'.1
    rw [s.2.2.2.2] at h
    have := leftOf n;have := rightOf y;omega
  have z : val a.2 ∈ wires (Trail.front F c b'.1) := by
    apply allWires (q.wf _) n
    rcases s.2.2.2.1 with k|k <;> simp [eqn,k]
  obtain ⟨h,k,t⟩ := List.mem_map.mp ((List.mem_append.mp z).resolve_right (by
    intro l;exact nonstage u ((stageInfo q.ok.fr).1 l)))
  have eq := sameGate q.ok.fr ((q.dom _).1 y) ((q.dom _).2.1 k) t
  rw [eq,←e] at k
  exact (q.dom _).2.2 _ y k

end
end MC.Cut.Strip.Portals
