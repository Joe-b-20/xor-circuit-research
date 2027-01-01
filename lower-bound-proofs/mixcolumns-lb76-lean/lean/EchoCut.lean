import EchoPhysical
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def missing (I : Word) := outputs.filter fun x => !I.contains x

theorem fixEnd (u : T ∈ I) (e : ∀ x ∈ I, f x = false) (o : outputs ⊆ F.map val ++ I) :
    ∃ L : List Gate, containsAll (shelf I T f F) L ∧
      outputs ⊆ L.map val ++ shelf I T f F ∧ L.length = (missing (shelf I T f F)).length := by
  let J := shelf I T f F
  let L := (missing J).map (fun x => (x ^^^ T,T))
  have z (x) (m : x ∈ missing J) : x ^^^ T ∈ J := by
    obtain ⟨y,n⟩ := List.mem_filter.mp m
    have s := onShelf e (o y) T
    rw [movedBy] at s;split at s
    · exact s
    rw [List.contains_iff_mem.mpr (show x ∈ J from s)] at n
    contradiction
  refine ⟨L,?_,?_,List.length_map _⟩
  · apply Trail.together
    intro g m
    obtain ⟨x,v,rfl⟩ := List.mem_map.mp m
    exact ⟨z x v,show T ∈ shelf I T f F from List.mem_append_right _ u⟩
  intro x m
  by_cases n : x ∈ J
  · exact List.mem_append_right _ n
  have p : x ∈ missing J := List.mem_filter.mpr ⟨m,by simp [n]⟩
  exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map_of_mem p,by simp [val];bv_decide⟩)

theorem joinStock (F G : List Gate) : wires (F++G) = F.map val ++ wires G := by
  simp [wires]

theorem joinValid : wellFormed (F++G) ↔ wellFormed G ∧ containsAll (wires G) F := by
  induction F with
  | nil => simp [containsAll]
  | cons g F ih =>
    rw [List.cons_append,wf_cons,ih,joinStock,containsAll]
    exact ⟨fun ⟨⟨a,b⟩,c,d⟩ => ⟨c,a,b,d⟩,fun ⟨a,b,c,d⟩ => ⟨⟨b,c⟩,a,d⟩⟩

/-- The physical saving counts *all* duplicate translated results.
Repair costs count only missing targets and values lacking even one pair
of earlier representatives. This statement needs no bound on routed cost. -/
theorem physicalEdit (p : Computes (F++G)) (u : T ∈ wires G)
    (e : ∀ x ∈ wires G, f x = false) :
    ∃ H, Computes H ∧ H.length + num (duplicate (wires G) T f) F ≤
      (F++G).length + num (hard (wires G) T f) F + (missing (shelf (wires G) T f F)).length := by
  obtain ⟨v,w⟩ := joinValid.mp p.1
  have o : outputs ⊆ F.map val ++ wires G := by rw [←joinStock];exact fun _ m => p.2 _ m
  obtain ⟨K,a,b,c⟩ := rewire u e w
  obtain ⟨L,h,y,z⟩ := fixEnd u e o
  refine ⟨(L++K)++G,⟨joinValid.mpr ⟨v,Supply.appendRun a (Bundle.monoRun h b)⟩,?_⟩,?_⟩
  · intro x m
    rw [joinStock,List.map_append,List.append_assoc]
    exact List.mem_append.mpr ((List.mem_append.mp (y m)).imp_right (fun n => b n))
  simp only [List.length_append];omega

def Stable (F : List Gate) :=
  ∀ A B, F = A ++ B → ∀ T ∈ wires B, ∀ f : Flag, (∀ x ∈ wires B, f x = false) →
    num (duplicate (wires B) T f) A ≤
    num (hard (wires B) T f) A + (missing (shelf (wires B) T f A)).length

theorem stable (p : Minimum F) : Stable F := by
  rintro A B rfl T u f e
  obtain ⟨H,w,z⟩ := physicalEdit p.1 u e
  have := p.2 H w
  omega

theorem missingWt (e : ∀ x ∈ I, f x = false) (o : outputs ⊆ F.map val ++ I) (T : Mask) :
    (missing (shelf I T f F)).length ≤ wt outputs f := by
  have n : outputs.Nodup := (List.nodup_append.mp (endpoints false).2.2.2.2.2.2.1).2.1
  apply subLen (n.filter _)
  intro x m
  obtain ⟨y,k⟩ := List.mem_filter.mp m
  refine List.mem_filter.mpr ⟨y,?_⟩
  have l := onShelf e (o y) T
  rw [movedBy] at l;split at l
  · assumption
  rw [List.contains_iff_mem.mpr l] at k
  contradiction

end
end MC.Cut.Strip.Echo
