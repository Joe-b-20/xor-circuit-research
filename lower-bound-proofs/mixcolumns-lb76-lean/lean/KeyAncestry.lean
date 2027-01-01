import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles

/-- A coordinate enters the visible computation on this particular key. -/
def entryBit (F : List Gate) (K : Mask) (i : Nat) :=
  ∃ g ∈ F.filter Seventh.incoming, key (val g) = K ∧ (edge g).getLsbD i

/-- Tracing a visible wire backwards through entries preserves its key.
Every coordinate that changes from the root must occur on some such edge. -/
theorem keyAncestor (wf : wellFormed F) (m : x ∈ wires F) (q : ¬quiet x) :
    ∃ r ∈ base F, key r = key x ∧ ∀ i, x.getLsbD i ≠ r.getLsbD i → entryBit F (key x) i := by
  revert q
  apply ancestors (P := fun y => ¬quiet y → ∃ r ∈ base F, key r = key y ∧
    ∀ i, y.getLsbD i ≠ r.getLsbD i → entryBit F (key y) i) wf _ _ m
  · intro y h _ ny
    exact ⟨y,List.mem_append_right _ (List.mem_filter.mpr ⟨h,by simp [ny]⟩),rfl,
      fun _ ne => (ne rfl).elim⟩
  intro g h u v ng
  by_cases j : incoming g
  · obtain ⟨e,k,t⟩ := edgeData j
    have r : ∃ a ∈ base F, key a = key (tail g) ∧
        ∀ i, (tail g).getLsbD i ≠ a.getLsbD i → entryBit F (key (tail g)) i := by
      unfold tail at t ⊢
      by_cases z : quiet g.1
      · rw [if_pos z] at t ⊢; exact v t
      rw [if_neg z] at t ⊢; exact u t
    obtain ⟨a,z,d,b⟩ := r
    refine ⟨a,z,d.trans e.symm,?_⟩
    intro i f
    by_cases same : (tail g).getLsbD i = a.getLsbD i
    · refine ⟨g,List.mem_filter.mpr ⟨h,j⟩,rfl,?_⟩
      rw [←k,BitVec.getLsbD_xor,same]
      revert f
      cases (val g).getLsbD i <;> cases a.getLsbD i <;> decide
    rw [e]
    exact b i same
  exact ⟨val g,List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨h,by simp [ng,j]⟩)),rfl,fun _ ne => (ne rfl).elim⟩

/-- The same pair of roots works simultaneously for every coordinate. -/
theorem keyExit (p : Valid F) (m : g ∈ exits2 F) :
    ∃ a ∈ base F, ∃ b ∈ base F, key a = key g.1 ∧ key b = key g.1 ∧
    ∀ i, (val g).getLsbD i ≠ (a ^^^ b).getLsbD i → entryBit F (key g.1) i := by
  obtain ⟨l,r,n,t,e⟩ := fromExit p m
  obtain ⟨a,ma,ea,ha⟩ := keyAncestor p.ok.1 l n
  obtain ⟨b,mb,eb,hb⟩ := keyAncestor p.ok.1 r t
  refine ⟨a,ma,b,mb,ea,eb.trans e.symm,?_⟩
  intro i h
  by_cases x : g.1.getLsbD i = a.getLsbD i
  · rw [e]
    apply hb i
    intro y
    apply h
    rw [val,BitVec.getLsbD_xor,x,y,BitVec.getLsbD_xor]
  exact ha i x

theorem keyRow (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) (m : x ∈ primary (col 2)) :
    ∃ K a, a ∈ base F ∧ ∃ b ∈ base F, key a = K ∧ key b = K ∧
    ∀ i, x.getLsbD i ≠ (a ^^^ b).getLsbD i → entryBit F K i := by
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp (out m)
  exact ⟨key g.1,keyExit p k⟩

theorem keyExitEither (p : Valid F) (m : g ∈ exits2 F) (i : Nat) (t : (val g).getLsbD i) :
    entryBit F (key g.1) i ∨
    ∃ a ∈ base F, ∃ b ∈ base F, key a = key g.1 ∧ key b = key g.1 ∧ (a ^^^ b).getLsbD i := by
  obtain ⟨a,ma,b,mb,ea,eb,h⟩ := keyExit p m
  by_cases e : (a ^^^ b).getLsbD i
  · exact .inr ⟨a,ma,b,mb,ea,eb,e⟩
  exact .inl (h _ fun f => e (f ▸ t))
end MC.Cut.Strip.Fold.Triad.Exterior
