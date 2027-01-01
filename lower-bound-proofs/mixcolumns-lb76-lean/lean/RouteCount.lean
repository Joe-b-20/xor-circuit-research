import RoutePlace
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical

def weightAt (F : List Gate) (g : Gate) := retained F g + (usesAt F g).length
def extraAt (F : List Gate) (g : Gate) := weightAt F g - 1
def absent (F : List Gate) := (F.map fun g => 1 - weightAt F g).sum
def repeats (F : List Gate) := (F.map (extraAt F)).sum
def shared (F : List Gate) := F.filter fun g => decide (0 < extraAt F g)
def exposure (F : List Gate) := ((shared F).map fun g => (foreign F g).length).sum
variable {tag : Gate → Mask}
theorem recount (F : List Gate) :
    (F.map (weightAt F)).sum = (F.filter fun g => (stage F).contains (val g)).length +
      (positions.map (size F)).sum := by
  suffices ∀ G : List Gate, (G.map (weightAt F)).sum =
      (G.filter fun g => (stage F).contains (val g)).length +
        (positions.map fun j => (G.filter (privateAt F j)).length).sum from this F
  intro G
  induction G with
  | nil =>
    rw [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Nat.zero_add]
    exact (zeros (by intro x m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m;rfl)).symm
  | cons g G ih =>
    have cross (s : List Nat) :
        (s.map fun j => ((g::G).filter (privateAt F j)).length).sum =
        (s.filter fun j => privateAt F j g).length + (s.map fun j => (G.filter (privateAt F j)).length).sum := by
      induction s with
      | nil => simp
      | cons j s k =>
        rw [List.map_cons,List.sum_cons,k,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        cases privateAt F j g <;> simp <;> omega
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons,cross,weightAt,usesAt,retained]
    by_cases e : val g ∈ stage F <;> simp [e] <;> omega

theorem balance (F : List Gate) : F.length + repeats F = routedCost F + absent F := by
  change _ = (F.filter fun g => (stage F).contains (val g)).length +
    (positions.map (size F)).sum + _
  rw [←recount]
  unfold repeats absent
  suffices ∀ G : List Gate, G.length + (G.map (extraAt F)).sum =
      (G.map (weightAt F)).sum + (G.map fun g => 1 - weightAt F g).sum from this _
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons];rw [extraAt];omega

theorem extraBound (p : Valid F) (m : g ∈ F) : extraAt F g ≤ (foreign F g).length := by
  unfold extraAt weightAt retained
  by_cases h : val g ∈ stage F
  · have t : usesAt F g = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j _ v
      have y := (boxInfo _ j F).1 h
      simp [privateAt,y] at v
    rw [if_pos h,t,List.length_nil];omega
  have := perGate p m h;rw [if_neg h];omega

theorem upperExposure (p : Valid F) : repeats F ≤ exposure F := by
  suffices ∀ G : List Gate, G ⊆ F → (G.map (extraAt F)).sum ≤
      ((G.filter fun g => decide (0 < extraAt F g)).map fun g => (foreign F g).length).sum
      from this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro y
    obtain ⟨m,s⟩ := List.cons_subset.mp y
    have d := ih s
    rw [List.map_cons,List.sum_cons,List.filter_cons];split
    · rw [List.map_cons,List.sum_cons];have := extraBound p m;omega
    next e => simp at e;omega

theorem trace (p : Forward F (F.map tag)) (q : i ∈ foreign F g) :
    ∃ x ∈ inputs, x ∉ seed (project i) false ∧ Leads F x (val g) ∧
      ∃ y ∈ primary (col i), Leads F (val g) y ∧
        ∃ z ∈ missing (project i) false F tag, Leads F x z ∧ Leads F z y := by
  obtain ⟨s,v⟩ := List.mem_filter.mp q
  obtain ⟨⟨y,b,h⟩,n⟩ := of_decide_eq_true v
  unfold Confined at n
  obtain ⟨x,t⟩ := Classical.not_forall.mp n
  obtain ⟨d,k⟩ := Classical.not_imp.mp t
  obtain ⟨l,e⟩ := Classical.not_imp.mp k
  have w : Leads F x y := by
    clear b
    induction h with
    | here => exact l
    | via a m t ih => exact .via ih m t
  refine ⟨x,d,e,l,y,b,h,?_⟩
  by_cases a : Joint.mark F tag i y
  · exact onPath p rfl d e w a
  have ticket : ∀ j ∈ positions, (primary (col j)).all (tickets (project j) (start false)).contains :=
    by native_decide
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp (ticket _ s) y b))
  obtain ⟨b1,d1⟩ := List.mem_filter.mp u
  have o := named i s
  have q1 : t.1 ∈ wires F := by
    rw [o.1] at b
    obtain ⟨j,v,r⟩ := List.mem_map.mp b
    rw [←r];exact p.ok.2 (o.2 _ v).1
  have q2 : t.1 ∈ tickets (project i) (demand false F tag) :=
    List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨List.mem_append.mpr (.inr b1),d1⟩,rfl⟩
  unfold Joint.mark at a
  rw [flowEq p rfl] at a
  exact ⟨t.1,List.mem_filter.mpr ⟨q1,Bool.and_eq_true_iff.mpr
    ⟨by rw [Bool.eq_false_iff.mpr a];rfl,List.contains_iff_mem.mpr q2⟩⟩,w,.here⟩
end
end MC.Cut.Strip.Routes
