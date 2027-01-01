import JointBudget
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def Clear (F : List Gate) (tag : Gate → Mask) :=
  ∀ i ∈ positions, ∀ x ∈ missing (project i) false F tag, False

theorem clearOf (c : lostCount false F tag = 0) : Clear F tag := by
  intro i u x m
  have q : 0 < lossAt false F tag i := List.length_pos_of_mem m
  have a : ∀ L : List Nat, i ∈ L → 0 < (L.map (lossAt false F tag)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t L ih =>
      intro h
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp h with rfl|b
      · omega
      have := ih b;omega
  exact Nat.ne_of_gt (a _ u) c

def Quiet (F : List Gate) (tag : Gate → Mask) (i : Nat) :=
  ∀ x ∈ missing (project i) false F tag, False

def Obstruction34 (F : List Gate) (tag : Gate → Mask) :=
  (∃ z, z ∈ missing (project 3) false F tag) ∨
    ∃ j ∈ dirty F tag, j ≠ 3 ∧ j ≠ 4 ∧ ∃ g ∈ F,
      j ∈ sites F tag g ∧ val g ∈ box (stage F) 4 F ∧ val g &&& stripe 3 ≠ 0 ∧
      ∃ x ∈ inputs, x &&& stripe 3 ≠ 0 ∧ ∃ z ∈ missing (project j) false F tag,
        Leads F x z ∧ Leads F z (val g)

theorem quiet3 (c : ¬Obstruction34 F tag) : Quiet F tag 3 :=
  fun x m => c (.inl ⟨x,m⟩)
theorem clear34 (c : Clear F tag) : ¬Obstruction34 F tag := by
  rintro (⟨z,m⟩|⟨j,h,_,_,g,_,_,_,_,x,_,_,z,m,_⟩)
  · exact c 3 (by decide) z m
  exact c _ (List.mem_filter.mp h).1 z m

def mark (F : List Gate) (tag : Gate → Mask) (i : Nat) (x : Mask) :=
  (project i).lit (vector (supply false F tag) x)

theorem demandMark (p : Forward F (F.map tag)) (c : Quiet F tag i)
    (_s : i ∈ positions) (w : x ∈ wires F) (v : x ∈ tickets (project i) (demand false F tag)) :
    mark F tag i x := by
  apply Classical.byContradiction
  intro a
  unfold mark at a
  rw [flowEq p rfl] at a
  exact c x (List.mem_filter.mpr ⟨w,Bool.and_eq_true_iff.mpr
    ⟨by rw [Bool.eq_false_iff.mpr a];rfl,List.contains_iff_mem.mpr v⟩⟩)

theorem parents (p : Forward F (F.map tag)) (c : Quiet F tag i)
    (s : i ∈ positions) (m : g ∈ F) (v : mark F tag i (val g)) :
    mark F tag i g.1 ∧ mark F tag i g.2 := by
  unfold mark at v
  rw [gatePort _ p.fr tag m] at v
  constructor
  · apply demandMark p c s (allWires p.ok.1 m (by simp [eqn]))
    exact List.mem_map.mpr ⟨(g.1,tag g),List.mem_filter.mpr ⟨List.mem_append.mpr
      (.inl (List.mem_flatMap.mpr ⟨g,m,by simp⟩)),v⟩,rfl⟩
  apply demandMark p c s (allWires p.ok.1 m (by simp [eqn]))
  exact List.mem_map.mpr ⟨(g.2,tag g),List.mem_filter.mpr ⟨List.mem_append.mpr
    (.inl (List.mem_flatMap.mpr ⟨g,m,by simp⟩)),v⟩,rfl⟩

theorem markAt (p : Forward F (F.map tag)) (s : i ∈ positions)
    (m : g ∈ F) (v : mark F tag i (val g)) : onSite i (tag g) := by
  unfold mark at v
  rw [gatePort _ p.fr tag m] at v
  apply bne_iff_ne.mpr
  intro h
  have e := extract _ s (tag g) 0 (h.trans (nib0 _).symm)
  apply of_decide_eq_true v
  simpa using e

theorem markLive (p : Forward F (F.map tag)) (c : Quiet F tag i)
    (s : i ∈ positions) (m : g ∈ F) (v : mark F tag i (val g))
    (u : val g ∉ box (stage F) i F) : live F tag i g := by
  obtain ⟨l,r⟩ := parents p c s m v
  have a {y} (z : mark F tag i y) : dead (box (stage F) i F) F tag i y = false := by
    apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨h,k,b⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp t).2
    obtain ⟨e,d⟩ := Bool.and_eq_true_iff.mp b
    rw [← beq_iff_eq.mp e] at z
    rw [markAt p s k z] at d
    contradiction
  simp [live,saved,pay,markAt p s m v,u,a l,a r]

theorem marked3 (p : Forward F (F.map tag)) (c : Quiet F tag 3)
    (h : x ∈ primary (col 3)) : x ∈ wires F ∧ mark F tag 3 x := by
  have e : x ∈ wires F := by
    have m := named 3 (by decide)
    rw [m.1] at h
    obtain ⟨k,a,rfl⟩ := List.mem_map.mp h
    exact p.ok.2 (m.2 _ a).1
  have a : (primary (col 3)).all (tickets (project 3) (start false)).contains := by native_decide
  obtain ⟨t,u,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp (List.all_eq_true.mp a x h))
  obtain ⟨b,d⟩ := List.mem_filter.mp u
  exact ⟨e,demandMark p c (by decide) e (List.mem_map.mpr
    ⟨t,List.mem_filter.mpr ⟨List.mem_append.mpr (.inr b),d⟩,rfl⟩)⟩

theorem noCross (p : Forward F (F.map tag)) (c : Clear F tag) : ¬Crosses F tag := by
  intro t
  obtain ⟨j,h,_,g,_,_,x,_,_,z,v,_⟩ := cancellation p t
  exact c _ (List.mem_filter.mp h).1 _ v

theorem routed3 (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag)
    (v : val g ∈ box (stage F) 4 F) (m : g ∈ F) (d : val g &&& stripe 3 ≠ 0)
    (h : j ∈ sites F tag g) : j = 3 := by
  obtain ⟨s,l⟩ := List.mem_filter.mp h
  obtain ⟨u,t⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp l).1
  by_cases y : j = 4
  · subst j;simp [v] at u
  apply Classical.byContradiction;intro k
  apply d
  apply ancestors (P:=fun x => x &&& stripe 3 = 0) p.ok.1 _ _ (tailVal (List.mem_map_of_mem m))
  · intro x b r
    have q : ∀ i ∈ positions, i ≠ 3 → i ≠ 4 →
        (seed (project i) false).all (fun z => z &&& stripe 3 == 0) := by native_decide
    by_cases a : x ∈ seed (project j) false
    · exact beq_iff_eq.mp (List.all_eq_true.mp (q j s k y) x a)
    obtain ⟨z,n,w⟩ := onPath p rfl b a r (by rw [gatePort _ p.fr tag m];exact unpack t s)
    have l1 : 0 < lossAt false F tag j := List.length_pos_of_mem n
    exact Classical.byContradiction fun nz => c (.inr ⟨j,
      List.mem_filter.mpr ⟨s,decide_eq_true l1⟩,k,y,g,m,h,v,d,x,b,nz,z,n,w⟩)
  intro z _ a b;unfold val;bv_decide
end MC.Cut.Strip.Joint
