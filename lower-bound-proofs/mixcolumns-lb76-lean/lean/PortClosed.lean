import PortLedger
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {x : Mask}
variable {α : Type} [DecidableEq α]

def cut (C : Code α) (F : List Gate) (tag : Gate → Mask) := F.filter (C.lit ∘ tag)
def seed (C : Code α) (t : Bool) := tickets C (stop t)
def target (C : Code α) (t : Bool) := tickets C (start t)
def containsAll (I : Word) : List Gate → Prop
  | [] => True
  | g::G => g.1 ∈ G.map val ++ I ∧ g.2 ∈ G.map val ++ I ∧ containsAll I G

structure Closed (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) : Prop where
  run : containsAll (seed C t) (cut C F tag)
  outputs : target C t ⊆ (cut C F tag).map val ++ seed C t

theorem seedOf (C : Code α) (t : Bool) (fr : Fresh F) (tag : Gate → Mask)
    (u : x ∈ inputs) (v : C.lit (vector (supply t F tag) x)) : x ∈ seed C t := by
  have m : x ∈ primary (stop t) := by rw [(endpoints t).2.2.1];exact u
  obtain ⟨⟨a,b⟩,h,e⟩ := List.mem_map.mp m
  change a = x at e
  subst a
  have r : vector (supply t F tag) x = b :=
    readPort (by rw [inputsOf];exact wiresND fr) (List.mem_append.mpr (.inr h))
  rw [r] at v
  exact List.mem_map.mpr ⟨(x,b),List.mem_filter.mpr ⟨h,v⟩,rfl⟩

def missing (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) :=
  (wires F).filter (lost C (demand t F tag))

theorem keep (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    {B : Word} (covering : missing C t F tag ⊆ B) (u : x ∈ tickets C (demand t F tag))
    {G : List Gate} (sub : G ⊆ F) (m : x ∈ wires G) :
    x ∈ (cut C G tag).map val ++ (seed C t ++ B) := by
  by_cases v : C.lit (vector (supply t F tag) x) = true
  case neg =>
    rw [balanced p eq] at v
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (covering (List.mem_filter.mpr
      ⟨ticketsInside C p tag u,Bool.and_eq_true_iff.mpr ⟨by simp [v],List.contains_iff_mem.mpr u⟩⟩)))))
  rcases List.mem_append.mp m with i|i
  · obtain ⟨g,r,rfl⟩ := List.mem_map.mp i
    rw [gatePort _ p.fr tag (sub r)] at v
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨r,v⟩,rfl⟩))
  exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (seedOf C t p.fr tag i v))))

theorem extend (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    {B : Word} (covering : missing C t F tag ⊆ B) :
    containsAll (seed C t ++ B) (cut C F tag) ∧
    target C t ⊆ (cut C F tag).map val ++ (seed C t ++ B) := by
  constructor
  · suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
        containsAll (seed C t ++ B) (cut C G tag) from this F (List.Subset.refl _) p.ok.1
    intro G
    induction G with
    | nil => intro _ _;exact True.intro
    | cons g G ih =>
      intro s wf
      obtain ⟨i,k⟩ := List.cons_subset.mp s
      obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
      rw [cut,List.filter_cons]
      split
      next h =>
        have get (x) (m : x = g.1 ∨ x = g.2) : x ∈ tickets C (demand t F tag) := by
          refine List.mem_map.mpr ⟨(x,tag g),List.mem_filter.mpr ⟨List.mem_append.mpr
            (.inl (List.mem_flatMap.mpr ⟨g,i,?_⟩)),h⟩,rfl⟩
          rcases m with rfl|rfl <;> simp
        exact ⟨keep C p eq covering (get _ (.inl rfl)) k a,
          keep C p eq covering (get _ (.inr rfl)) k b,ih k w⟩
      exact ih k w
  intro z m
  have a : z ∈ tickets C (demand t F tag) := by
    obtain ⟨q,i,h⟩ := List.mem_map.mp m
    obtain ⟨l,r⟩ := List.mem_filter.mp i
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨List.mem_append.mpr (.inr l),r⟩,h⟩
  exact keep C p eq covering a (List.Subset.refl _) (ticketsInside C p tag a)

theorem closed (C : Code α) (p : Duality t F T U) (eq : U = F.map tag)
    (nil : losses C t F tag = 0) : Closed C t F tag := by
  have h := extend C p eq (B:=[]) (by rw [show missing C t F tag = [] from
    List.eq_nil_of_length_eq_zero nil];exact List.Subset.refl _)
  rw [List.append_nil] at h
  exact ⟨h.1,h.2⟩

theorem localMask {I : Word} (w : containsAll I F) (s : Mask)
    (b : ∀ x ∈ I, x &&& s = x) : ∀ x ∈ F.map val ++ I, x &&& s = x := by
  induction F with
  | nil => exact b
  | cons g G ih =>
    obtain ⟨a,d,e⟩ := w
    intro x m
    rcases List.mem_cons.mp m with rfl|r
    · have l := ih e _ a
      have u := ih e _ d
      unfold val;bv_decide
    exact ih e _ r

#print axioms MC.Ports.closed
end MC.Ports
