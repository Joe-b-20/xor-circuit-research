import StripRoute
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2600000
set_option maxRecDepth 7600
variable {F T : List Gate} {U : Word} {tag : Gate → Mask} {g : Gate} {i j : Nat}

def live (F : List Gate) (tag : Gate → Mask) (j : Nat) (g : Gate) :=
  let J := box (stage F) j F
  pay J tag j g && !saved J F tag j g
def sites (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  positions.filter fun j => live F tag j g
def volume (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  (F.filter (live F tag j)).length
def retained (F : List Gate) (g : Gate) := if val g ∈ stage F then 1 else 0
def load (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  retained F g + (sites F tag g).length

theorem partitionEach {α : Type} (f h : α → Bool) (s : List α) :
    (s.filter f).length ≤ (s.filter (fun g => f g && !h g)).length + (s.filter h).length := by
  induction s with
  | nil => simp
  | cons x s ih =>
    simp only [List.filter_cons]
    cases f x <;> cases h x <;> simp <;> omega

theorem recount (F : List Gate) (tag : Gate → Mask) :
    (F.map (load F tag)).sum = (F.filter fun g => (stage F).contains (val g)).length +
      (positions.map (volume F tag)).sum := by
  suffices ∀ G : List Gate, (G.map (load F tag)).sum =
      (G.filter fun g => (stage F).contains (val g)).length +
        (positions.map fun j => (G.filter (live F tag j)).length).sum from this F
  intro G
  induction G with
  | nil =>
    rw [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Nat.zero_add]
    exact (zeros (by intro x m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m;rfl)).symm
  | cons g G ih =>
    have cross (s : List Nat) :
        (s.map fun j => ((g::G).filter (live F tag j)).length).sum =
        (s.filter fun j => live F tag j g).length + (s.map fun j => (G.filter (live F tag j)).length).sum := by
      induction s with
      | nil => simp
      | cons j s k =>
        rw [List.map_cons,List.sum_cons,k,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        cases live F tag j g <;> simp <;> omega
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons,cross,load,sites,retained]
    by_cases e : val g ∈ stage F <;> simp [e] <;> omega

theorem chargeFloor (fr : Fresh F)
    (h : ∀ j ∈ positions, billAt j ≤ feeAt (stage F) j + volume F tag j + 4) :
    83 + unused F ≤ (F.map (load F tag)).sum := by
  have z := sum83 (stage F) (volume F tag) (fun _ => 0) (fun i v => by simpa using h i v)
  have x := Nat.le_trans (feesAt _) (stageInfo fr).2.2.2.2
  rw [recount]
  unfold unused
  omega

theorem once (w : wellFormed F) (r : Fresh F) (m : g ∈ F)
    (a : i ∈ sites F tag g) (b : j ∈ sites F tag g)
    (v : Confined F i (val g)) (z : Confined F j (val g)) : i = j := by
  have less {k l} (s : k ∈ sites F tag g) (t : l ∈ sites F tag g)
      (u : Confined F k (val g)) (y : Confined F l (val g)) (h : k < l) : False := by
    have cap := confinedPair w r (tailVal (List.mem_map_of_mem m)) (List.mem_filter.mp s).1
      (List.mem_filter.mp t).1 h u y
    have d := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp t).2).1).1
    simp [cap] at d
  exact Nat.le_antisymm (Nat.le_of_not_gt (less b a z v)) (Nat.le_of_not_gt (less a b v z))

theorem unpack {x : Mask} (a : onSite j x) (u : j ∈ positions) : (project j).lit x := by
  apply decide_eq_true
  intro h
  exact bne_iff_ne.mp a (vanish u h)

def Affected (F : List Gate) (tag : Gate → Mask) (g : Gate) (j : Nat) :=
  j ∈ sites F tag g ∧ 2 ≤ (sites F tag g).length ∧
  ∃ x ∈ inputs, x ∉ seed (project j) false ∧
    ∃ y ∈ missing (project j) false F tag, Leads F x y ∧ Leads F y (val g)

theorem traceOne (p : Forward F U) (eq : U = F.map tag)
    (m : g ∈ F) (a : j ∈ sites F tag g) (b : 2 ≤ (sites F tag g).length)
    (n : ¬Confined F j (val g)) : Affected F tag g j := by
  unfold Confined at n
  simp only [Classical.not_forall] at n
  obtain ⟨x,u,d,o⟩ := n
  obtain ⟨t,k⟩ := List.mem_filter.mp a
  have v := unpack (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).1).2 t
  exact ⟨a,b,x,u,o,onPath p eq u o d (by rw [gatePort _ p.fr tag m];exact v)⟩

theorem chooseSites (p : Forward F U) (eq : U = F.map tag)
    (m : g ∈ F) : ∃ l : List Nat, l.Nodup ∧ (∀ j ∈ l, Affected F tag g j) ∧
      load F tag g ≤ 1 + l.length := by
  by_cases b : 2 ≤ (sites F tag g).length
  · have nd : (sites F tag g).Nodup := (show positions.Nodup by decide).filter _
    have x : val g ∉ stage F := by
      intro h
      have z : sites F tag g = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _ d
        have y := (boxInfo (stage F) j F).1 h
        simp [live,pay,y] at d
      rw [z] at b;contradiction
    rw [load,retained,if_neg x,Nat.zero_add]
    by_cases e : ∃ i ∈ sites F tag g, Confined F i (val g)
    · obtain ⟨i,u,c⟩ := e
      refine ⟨(sites F tag g).erase i,nd.erase _,?_,?_⟩
      · intro j h
        have z := List.mem_of_mem_erase h
        apply traceOne p eq m z b
        intro d
        exact (List.Nodup.not_mem_erase nd) ((once p.ok.1 p.fr m z u d c) ▸ h)
      rw [List.length_erase_of_mem u];omega
    exact ⟨sites F tag g,nd,fun j h => traceOne p eq m h b (fun z => e ⟨j,h,z⟩),by omega⟩
  refine ⟨[],by simp,by simp,?_⟩
  unfold load retained
  split
  next h =>
    have z : sites F tag g = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro j _ d
      have y := (boxInfo (stage F) j F).1 h
      simp [live,pay,y] at d
    simp [z]
  simp only [List.length_nil];omega
end MC.Cut.Strip
