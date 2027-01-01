import ZoneLedger
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical

/-- A wire lies on some path to an output at position i.
This is ordinary ancestry, before parity cancellation. -/
def path (F : List Gate) (i : Nat) (x : Mask) :=
  ∃ y ∈ primary (col i), Leads F x y

def usedAt (F : List Gate) (i : Nat) (x : Mask) :=
  decide (path F i x ∨ ((i = 0 ∨ i = 3) ∧
    path F (i+1) x ∧ x ∈ box (stage F) (i+1) F))

structure Valid (F : List Gate) : Prop where
  ok : Computes F
  fr : Fresh F

theorem selected (m : x ∈ primary (col i)) : usedAt F i x :=
  decide_eq_true (.inl ⟨x,m,.here⟩)

theorem borrowed (a : i = 0 ∨ i = 3) (b : x ∈ box (stage F) (i+1) F)
    (m : usedAt F (i+1) x) : usedAt F i x := by
  have t := of_decide_eq_true m
  exact decide_eq_true (.inr ⟨a,t.resolve_right (by intro v;omega),b⟩)

theorem pathParent (m : g ∈ F) (u : x = g.1 ∨ x = g.2) (v : path F i (val g)) :
    path F i x := by
  obtain ⟨y,d,e⟩ := v
  refine ⟨y,d,?_⟩
  have h : Leads F x (val g) := .via .here m u
  clear m u d
  generalize val g = z at e h
  induction e with
  | here => exact h
  | via l k w ih => exact .via ih k w

theorem Valid.closed (p : Valid F) (g : Gate) (m : g ∈ F) (i : Nat) (_s : i ∈ positions)
    (v : usedAt F i (val g)) : usedAt F i g.1 ∧ usedAt F i g.2 := by
  rcases of_decide_eq_true v with a|⟨b,a,c⟩
  · exact ⟨decide_eq_true (.inl (pathParent m (.inl rfl) a)),
      decide_eq_true (.inl (pathParent m (.inr rfl) a))⟩
  obtain ⟨l,r⟩ := sealBox p.fr (stageInfo p.fr).2.2.2.1 (i+1) _ m c
  exact ⟨decide_eq_true (.inr ⟨b,pathParent m (.inl rfl) a,l⟩),
    decide_eq_true (.inr ⟨b,pathParent m (.inr rfl) a,r⟩)⟩

def privateAt (F : List Gate) (j : Nat) (g : Gate) :=
  usedAt F j (val g) && !(box (stage F) j F).contains (val g)
def size (F : List Gate) (j : Nat) := (F.filter (privateAt F j)).length
def delta (F : List Gate) (j : Nat) := feeAt (stage F) j + size F j + 4 - billAt j

theorem groupRun (p : Valid F) (u : j ∈ positions) :
    ∃ Q, containsAll (0::box (stage F) j F) Q ∧
      primary (col j) ⊆ Q.map val ++ (0::box (stage F) j F) ∧ Q.length = size F j := by
  let J := box (stage F) j F
  have got : ∀ G : List Gate, ∀ x ∈ wires G, usedAt F j x →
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
  exact got _ x (p.ok.2 _ ((Zones.zoneSeeds _ u).2.2 m)) (selected m)

theorem atLeast (p : Valid F) (u : j ∈ positions) :
    billAt j ≤ feeAt (stage F) j + size F j + 4 := by
  obtain ⟨Q,w,o,e⟩ := groupRun p u
  rw [← e]
  exact runBound u (stageInfo p.fr).2.2.1 F w o

theorem insideRun (p : Valid F) (u : j ∈ positions) :
    ∃ Q, containsAll (0::((box (stage F) j F).filter (usedAt F j))) Q ∧
      primary (col j) ⊆ Q.map val ++ (0::((box (stage F) j F).filter (usedAt F j))) ∧ Q.length = size F j := by
  let J := ((box (stage F) j F).filter (usedAt F j))
  have got : ∀ G : List Gate, ∀ x ∈ wires G, usedAt F j x →
      x ∈ (G.filter (privateAt F j)).map val ++ (0::J) := by
    intro G x h a
    by_cases b : x ∈ J
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ b))
    rcases List.mem_append.mp h with d|d
    · obtain ⟨k,m,rfl⟩ := List.mem_map.mp d
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨m,Bool.and_eq_true_iff.mpr ⟨a,by simpa [J,a] using b⟩⟩)))
    exact (b (List.mem_filter.mpr ⟨(boxInfo _ _ _).1 ((stageInfo p.fr).1 d),a⟩)).elim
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
  exact got _ x (p.ok.2 _ ((Zones.zoneSeeds _ u).2.2 m)) (selected m)

def ground (F : List Gate) := (wires F).filter (usedAt F 0)

theorem setup (p : Valid F) : Sealed (ground F) F ∧ goals ⊆ ground F := by
  constructor
  · have y : Sealed (ground F) F := by
      intro g m a
      obtain ⟨l,r⟩ := p.closed _ m 0 (by decide) (List.mem_filter.mp a).2
      exact ⟨List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),l⟩,
        List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),r⟩⟩
    exact y
  · have z : goals ⊆ ground F := by
      intro x m
      have a := Zones.zoneSeeds 0 (by decide)
      exact List.mem_filter.mpr ⟨p.ok.2 _ (a.2.2 m), selected m⟩
    exact z
theorem areaBound (_p : Valid F) : area (ground F) F ≤ area (stage F) F + size F 0 := by
  have e := (boxInfo (stage F) 0 F).2.1
  rw [if_neg (by decide)] at e
  suffices ∀ G : List Gate, area (ground F) G ≤ area (stage F) G +
      (G.filter (privateAt F 0)).length from this F
  intro G
  induction G with
  | nil => simp [area]
  | cons g G ih =>
    unfold area at *
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split
    next v =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp v
      have a := (List.mem_filter.mp (List.contains_iff_mem.mp l)).2
      by_cases b : val g ∈ stage F
      · have z : region (stage F) g := Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr b,r⟩
        rw [if_pos z];split <;> simp only [List.length_cons] <;> omega
      have z : privateAt F 0 g := by simp [privateAt,a,e,b]
      rw [if_pos z];split <;> simp only [List.length_cons] <;> omega
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem fullRun (p : Valid F) (m : i ∈ positions) (b : ¬dropHigh i) :
    Back.Full (fun j => book j (stage F)) i (size F i) := by
  obtain ⟨Q,w,o,l⟩ := groupRun p m
  have r := (boxInfo (stage F) i F).2.1
  rw [if_neg b] at r
  rw [r] at w o
  have d := Back.pack m (Back.purePlus p.fr) w o (Nat.le_of_eq l)
  simp only [Back.bookUnit] at d;exact d


end
end MC.Cut.Strip.Routes
