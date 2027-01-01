import JointResult
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

def footprint (j : Nat) := stripe j ||| stripe (prev j) ||| (if extra j then stripe 7 else 0)
def insideZone (j : Nat) (x : Mask) := (x &&& footprint j) == x
/-- No parent may leave a group that contains the whole result. -/
def ClosedAt (F : List Gate) :=
  ∀ g ∈ F, ∀ j ∈ positions, insideZone j (val g) → insideZone j g.1 ∧ insideZone j g.2

structure Local (F : List Gate) : Prop where
  ok : Computes F
  fr : Fresh F
  closed : ClosedAt F

def privateAt (F : List Gate) (j : Nat) (g : Gate) :=
  insideZone j (val g) && !(box (stage F) j F).contains (val g)
def size (F : List Gate) (j : Nat) := (F.filter (privateAt F j)).length
def delta (F : List Gate) (j : Nat) := feeAt (stage F) j + size F j + 4 - billAt j

theorem zoneSeeds : ∀ j ∈ positions,
    (inputs.all fun x => !insideZone j x || (seed (project j) false).contains x) ∧
    (primary (col j)).all (insideZone j) ∧ primary (col j) ⊆ outputs := by
  have z : ∀ j ∈ positions,
      (inputs.all fun x => !insideZone j x || (seed (project j) false).contains x) ∧
      (primary (col j)).all (insideZone j) ∧ (primary (col j)).all outputs.contains := by
    native_decide
  intro j s
  obtain ⟨a,b,c⟩ := z _ s
  exact ⟨a,b,fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp c _ m)⟩

theorem confined (p : Local F) (u : j ∈ positions) (v : insideZone j x) :
    Confined F j x := by
  intro y h a
  induction a with
  | here =>
    have b := List.all_eq_true.mp (zoneSeeds _ u).1 y h
    simp [v] at b
    exact b
  | via _ m t ih =>
    obtain ⟨a,b⟩ := p.closed _ m _ u v
    apply ih
    rcases t with rfl|rfl <;> assumption

theorem groupRun (p : Local F) (u : j ∈ positions) :
    ∃ Q, containsAll (0::box (stage F) j F) Q ∧
      primary (col j) ⊆ Q.map val ++ (0::box (stage F) j F) ∧ Q.length = size F j := by
  let J := box (stage F) j F
  have got : ∀ G : List Gate, ∀ x ∈ wires G, insideZone j x →
      x ∈ (G.filter (privateAt F j)).map val ++ (0::J) := by
    intro G x h a
    by_cases b : x ∈ J
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ b))
    rcases List.mem_append.mp h with d|d
    · obtain ⟨k,m,rfl⟩ := List.mem_map.mp d
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨m,Bool.and_eq_true_iff.mpr ⟨a,by simpa using b⟩⟩)))
    exact (b ((boxInfo _ _ _).1 ((stageInfo p.fr).1 d))).elim
  refine ⟨F.filter (privateAt F j),?_,?_,rfl⟩
  · suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
        containsAll (0::J) (G.filter (privateAt F j)) from this _ (List.Subset.refl _) p.ok.1
    intro G
    induction G with
    | nil => exact fun _ _ => True.intro
    | cons k G ih =>
      intro sub w
      obtain ⟨a,b⟩ := List.cons_subset.mp sub
      obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp w
      rw [List.filter_cons];split
      next h =>
        obtain ⟨d,e⟩ := p.closed _ a _ u (Bool.and_eq_true_iff.mp h).1
        exact ⟨got G _ l d,got G _ r e,ih b s⟩
      exact ih b s
  intro x m
  exact got _ x (p.ok.2 _ ((zoneSeeds _ u).2.2 m)) (List.all_eq_true.mp (zoneSeeds _ u).2.1 x m)

theorem atLeast (p : Local F) (u : j ∈ positions) :
    billAt j ≤ feeAt (stage F) j + size F j + 4 := by
  obtain ⟨Q,w,o,e⟩ := groupRun p u
  rw [← e]
  exact runBound u (stageInfo p.fr).2.2.1 F w o

theorem disjointSites (p : Local F) (h : g ∈ F) (a : i ∈ positions) (b : j ∈ positions)
    (l : privateAt F i g) (r : privateAt F j g) : i = j := by
  have both {k t} (s : k ∈ positions) (u : t ∈ positions)
      (v : privateAt F k g) (w : privateAt F t g) (lt : k < t) : False := by
    have z := confinedPair p.ok.1 p.fr (tailVal (List.mem_map_of_mem h)) s u lt
      (confined p s (Bool.and_eq_true_iff.mp v).1) (confined p u (Bool.and_eq_true_iff.mp w).1)
    simp [privateAt,z] at w
  exact Nat.le_antisymm (Nat.le_of_not_gt (both b a r l)) (Nat.le_of_not_gt (both a b l r))

theorem distinctCost (p : Local F) :
    kept F + (positions.map (size F)).sum ≤ F.length := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter fun g => (stage F).contains (val g)).length +
      (positions.map fun j => (G.filter (privateAt F j)).length).sum ≤ G.length from
    this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil =>
    intro
    simp [show positions = [0,1,2,3,4,5,6,7] by decide]
  | cons g G ih =>
    intro sub
    obtain ⟨m,u⟩ := List.cons_subset.mp sub
    have step (L : List Nat) :
        (L.map fun j => ((g::G).filter (privateAt F j)).length).sum =
        (L.filter fun j => privateAt F j g).length +
        (L.map fun j => (G.filter (privateAt F j)).length).sum := by
      induction L with
      | nil => simp
      | cons h L t =>
        rw [List.map_cons,List.sum_cons,t,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        cases privateAt F h g <;> simp <;> omega
    have d := ih u
    rw [step,List.filter_cons,List.length_cons]
    split
    next t =>
      have z : (positions.filter fun j => privateAt F j g) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro j _ v
        have y := (boxInfo _ j F).1 (List.contains_iff_mem.mp t)
        simp [privateAt,y] at v
      rw [z,List.length_nil,List.length_cons];omega
    have a : (positions.filter fun j => privateAt F j g).length ≤ 1 := by
      have nd := (show positions.Nodup by decide).filter (fun j => privateAt F j g)
      cases e : positions.filter fun j => privateAt F j g with
      | nil => simp
      | cons i L =>
        cases L with
        | nil => simp
        | cons j L =>
          rw [e] at nd
          obtain ⟨s,v⟩ := List.mem_filter.mp (show i ∈ _ from e.symm ▸
            (show i ∈ i::j::L from List.mem_cons_self))
          obtain ⟨t,w⟩ := List.mem_filter.mp (show j ∈ _ from e.symm ▸
            (show j ∈ i::j::L from List.mem_cons_of_mem _ List.mem_cons_self))
          exact ((List.nodup_cons.mp nd).1 (List.mem_cons.mpr (.inl (disjointSites p m s t v w)))).elim
    omega

end MC.Cut.Strip.Zones
