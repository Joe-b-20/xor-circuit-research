import PortExtra
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2100000
set_option maxRecDepth 6600
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask}
variable {P : Test} {x : Mask} {g : Gate}

def Growing (P : Test) := ∀ a b : Mask,
    (∀ i, i < 8 → (project i).lit a → (project i).lit b) → P a → P b

def wide (k : Nat) : Test := fun z => decide (k ≤ hits positions z)
def starts (t : Bool) (P : Test) := primary ((stop t).filter fun p => P p.2)
def canceled (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  positions.flatMap fun i => missing (project i) t F tag

theorem widthGrows (k : Nat) : Growing (wide k) := by
  intro a b m n
  apply decide_eq_true
  have d : positions.Nodup := by native_decide
  apply Nat.le_trans (of_decide_eq_true n : k ≤ hits positions a)
  apply subLen (d.filter _)
  intro i v
  obtain ⟨i1,i2⟩ := List.mem_filter.mp v
  exact List.mem_filter.mpr ⟨i1,m i (List.mem_range.mp i1) i2⟩

theorem canceledLength (t : Bool) (F : List Gate) (tag : Gate → Mask) :
    (canceled t F tag).length = lostCount t F tag := by
  rw [canceled,List.length_flatMap];rfl

theorem inherit (p : Duality t F T U) (eq : U = F.map tag) (grows : Growing P)
    (m : g ∈ F) (h : P (tag g)) (d : x = g.1 ∨ x = g.2)
    (n : x ∉ canceled t F tag) :
    P (vector (supply t F tag) x) := by
  apply grows (tag g) _ _ h
  intro i hi v
  have u : x ∈ tickets (project i) (demand t F tag) := by
    refine List.mem_map.mpr ⟨(x,tag g),List.mem_filter.mpr ⟨List.mem_append.mpr
      (.inl (List.mem_flatMap.mpr ⟨g,m,?_⟩)),v⟩,rfl⟩
    rcases d with rfl|rfl <;> simp
  rw [balanced p eq]
  apply Classical.byContradiction
  intro off
  exact n (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_filter.mpr
    ⟨ticketsInside _ p tag u,Bool.and_eq_true_iff.mpr
      ⟨by rw [Bool.eq_false_iff.mpr off];rfl,List.contains_iff_mem.mpr u⟩⟩⟩)

theorem wideInput (p : Duality t F T U) (eq : U = F.map tag) (grows : Growing P)
    (m : g ∈ F) (h : P (tag g)) (d : x = g.1 ∨ x = g.2)
    {G : List Gate} (sub : G ⊆ F) (v : x ∈ wires G) :
    x ∈ (G.filter (P ∘ tag)).map val ++ (starts t P ++ canceled t F tag) := by
  by_cases c : x ∈ canceled t F tag
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr c)))
  have a := inherit p eq grows m h d c
  rcases List.mem_append.mp v with j|j
  · obtain ⟨y,l,rfl⟩ := List.mem_map.mp j
    rw [gatePort _ p.fr tag (sub l)] at a
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨l,a⟩,rfl⟩))
  have b : x ∈ primary (stop t) := by rw [(endpoints t).2.2.1];exact j
  obtain ⟨⟨z,y⟩,o,e⟩ := List.mem_map.mp b
  change z = x at e
  subst z
  have v : vector (supply t F tag) x = y :=
    readPort (by rw [inputsOf];exact wiresND p.fr) (List.mem_append.mpr (.inr o))
  rw [v] at a
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨(x,y),List.mem_filter.mpr ⟨o,a⟩,rfl⟩))))

/-- Any upward-closed family of positions selects a subprogram supplied by
the inputs satisfying that family and the same list of canceled wires. -/
theorem wideRun (p : Duality t F T U) (eq : U = F.map tag) (grows : Growing P) :
    containsAll (starts t P ++ canceled t F tag) (F.filter (P ∘ tag)) := by
  suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
      containsAll (starts t P ++ canceled t F tag) (G.filter (P ∘ tag))
    from this F (List.Subset.refl _) p.ok.1
  intro G
  induction G with
  | nil => intro _ _;exact True.intro
  | cons g G ih =>
    intro s wf
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    rw [List.filter_cons];split
    next h => exact ⟨wideInput p eq grows m h (.inl rfl) u a,
      wideInput p eq grows m h (.inr rfl) u b,ih u w⟩
    exact ih u w

theorem wideRank (p : Duality t F T U) (eq : U = F.map tag) (grows : Growing P)
    {a : Mask} (z : ∀ x ∈ starts t P, x &&& a = 0) {D : Word}
    (v : D ⊆ (F.filter (P ∘ tag)).flatMap eqn) (n : IndependentAt a D) :
    D.length ≤ lostCount t F tag := by
  have j := supported (wideRun p eq grows) a z
  have e := rankOf n (fun _ m => j _ (List.mem_append.mpr (.inl (v m))))
  rw [List.length_map,canceledLength] at e
  exact e
#print axioms MC.Ports.wideRank
end MC.Ports
