import FirstOne
import DirectInputs
import OneRepeat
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
open Core.Trim TwoHoles
variable {K : Mask}


/-- Every projection at the selected key was attained at a root or
at an entry whose edge actually touches this stripe. -/
private theorem projectAtOne (wf : wellFormed F) (nz : K ≠ 0)
    (R E : List Nib)
    (roots : ∀ x ∈ base F, key x = K → nib 1 x ∈ R)
    (steps : ∀ g ∈ F.filter incoming, nib 1 (edge g) ≠ 0 → nib 1 (val g) ∈ E)
    (m : x ∈ wires F) (k : key x = K) : nib 1 x ∈ R ++ E := by
  revert k
  apply ancestors (P := fun y => key y = K → nib 1 y ∈ R ++ E) wf _ _ m
  · intro y t _ e
    have vis : ¬quiet y := fun h => nz (e.symm.trans ((keyZero _).mp h))
    exact List.mem_append_left _ (roots _ (List.mem_append_right _
      (List.mem_filter.mpr ⟨t,by simp [vis]⟩)) e)
  intro g mg a b k
  by_cases e : incoming g
  · by_cases z : nib 1 (edge g) = 0
    · obtain ⟨l,r,_⟩ := edgeData e
      rw [←r,nibXor] at z
      have j : nib 1 (val g) = nib 1 (tail g) := by exact BitVec.xor_eq_zero_iff.mp z
      rw [j]
      have t := l.symm.trans k
      unfold tail at t ⊢
      by_cases q : quiet g.1
      · rw [if_pos q] at t ⊢;exact b t
      rw [if_neg q] at t ⊢;exact a t
    exact List.mem_append_right _ (steps _ (List.mem_filter.mpr ⟨mg,e⟩) z)
  have vis : ¬quiet (val g) := fun h => nz (k.symm.trans ((keyZero _).mp h))
  exact List.mem_append_left _ (roots _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨mg,by simp [vis,e]⟩))) k)

private theorem entryOneBit (u : nib 1 x ≠ 0) : ∃ i ∈ axes 1, x.getLsbD i := by
  apply Classical.byContradiction
  intro no
  have n : ∀ i ∈ axes 1, x.getLsbD i = false := by
    simpa only [not_exists,not_and,Bool.not_eq_true] using no
  simp [axes] at n
  apply u
  unfold nib
  bv_decide

private theorem fourUnits (_p : Valid F) (_out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F) :
    ∃ U : List Gate, U.length = 4 ∧
      (∀ g ∈ F.filter incoming, nib 1 (edge g) ≠ 0 → g ∈ U) ∧
      (∀ g ∈ U, g ∈ F.filter incoming ∧ nib 1 (edge g) ∈ ([1,2,4,8] : List Nib) ∧
        edge g &&& in12 ≠ 0) := by
  obtain ⟨a,ma,ea,_,ha⟩ := u8 1 (by decide)
  obtain ⟨b,mb,eb,_,hb⟩ := u8 9 (by decide)
  obtain ⟨c,mc,ec,_,hc⟩ := u8 17 (by decide)
  obtain ⟨d,md,ed,_,hd⟩ := u8 25 (by decide)
  refine ⟨[a,b,c,d],rfl,?_,?_⟩
  · intro g m ne
    obtain ⟨i,t,b⟩ := entryOneBit ne
    simp only [axes,List.mem_cons,List.not_mem_nil,or_false] at t ⊢
    rcases t with rfl|rfl|rfl|rfl
    · exact .inl (ha _ m b)
    · exact .inr (.inl (hb _ m b))
    · exact .inr (.inr (.inl (hc _ m b)))
    exact .inr (.inr (.inr (hd _ m b)))
  intro g m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨ma,by rw [ea];decide⟩
  · exact ⟨mb,by rw [eb];decide⟩
  · exact ⟨mc,by rw [ec];decide⟩
  exact ⟨md,by rw [ed];decide⟩

private theorem sameSupport {Y : List Nib} (d : X.Nodup) (u : X ⊆ Y)
    (l : Y.length ≤ X.length) : Y ⊆ X := by
  intro x m
  apply Classical.byContradiction
  intro n
  have t : (x::X).length ≤ Y.length :=
    subLen (List.nodup_cons.mpr ⟨n,d⟩) (fun _ m' => List.cons_subset.mpr ⟨m,u⟩ m')
  rw [List.length_cons] at t
  omega

private def wanted : List Nib := [7,11,13,14]

/-- At one repeated root, there are just six possible projection slots,
including both root values and four unit entries. Zero and the first
singleton occupy two. If all four triples occur, no nonzero even value
is available as the parent of any of these triples. -/
theorem missingWithRoots (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    {R : List Nib} (two : R.length = 2)
    (root : ∀ x ∈ base F, key x = K → nib 1 x ∈ R)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (nz : K ≠ 0) : ∃ t ∈ axes 1, ¬∃ x ∈ wires F, key x = K ∧ nib 1 x = nib 1 (row t) := by
  apply Classical.byContradiction
  intro no
  obtain ⟨U,len,cov,inc⟩ := fourUnits p out u8
  let E := U.map (fun g => nib 1 (val g))
  have step (g : Gate) (m : g ∈ F.filter incoming) (n : nib 1 (edge g) ≠ 0) :
      nib 1 (val g) ∈ E := List.mem_map.mpr ⟨g,cov _ m n,rfl⟩
  have cover (x : Mask) (m : x ∈ wires F) (e : key x = K) : nib 1 x ∈ R ++ E :=
    projectAtOne p.ok.1 nz R E root step m e
  have triple : wanted ⊆ R ++ E := by
    have rows : wanted ⊆ (axes 1).map (fun i => nib 1 (row i)) := by native_decide
    intro r m
    obtain ⟨i,t,rfl⟩ := List.mem_map.mp (rows m)
    obtain ⟨x,mx,k,e⟩ := Classical.byContradiction (fun z => no ⟨i,t,z⟩)
    exact e ▸ cover x mx k
  have parent (g : Gate) (m : g ∈ U) : nib 1 (tail g) ∈ R ++ E := by
    obtain ⟨u,_,l⟩ := inc g m
    obtain ⟨r,s⟩ := Flow.parents p (List.mem_filter.mp u).1
    exact cover _ (by unfold tail;split <;> assumption)
      ((edgeData (List.mem_filter.mp u).2).1.symm.trans (h _ u l))
  obtain ⟨g,mg,zero,ne,eq⟩ := firstOne p.ok
  have gu := cov g mg (fun z => ne (eq.symm.trans z))
  have unit : nib 1 (val g) ∈ ([1,2,4,8] : List Nib) := eq ▸ (inc g gu).2.1
  have sub : 0::nib 1 (val g)::wanted ⊆ R ++ E :=
    List.cons_subset.mpr ⟨zero ▸ parent g gu,List.cons_subset.mpr
      ⟨List.mem_append_right _ (List.mem_map.mpr ⟨g,gu,rfl⟩),triple⟩⟩
  have nd : (0::nib 1 (val g)::wanted).Nodup :=
    (show ∀ u ∈ ([1,2,4,8] : List Nib), (0::u::wanted).Nodup by decide) _ unit
  have rev := sameSupport nd sub (by simp [two,E,len,wanted])
  have roots : wanted ⊆ R := by
    intro t mt
    rcases List.mem_append.mp (triple mt) with mr|me
    · exact mr
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp me
    obtain ⟨i,e,_⟩ := inc b mb
    have j := rev (parent b mb)
    have veto : ∀ u ∈ ([1,2,4,8] : List Nib), ∀ x ∈ 0::u::wanted, ∀ y ∈ wanted,
        y ^^^ x ∉ ([1,2,4,8] : List Nib) := by decide
    rw [←(edgeData (List.mem_filter.mp i).2).2.1,nibXor] at e
    exact (veto _ unit _ j _ mt e).elim
  have bad : wanted.length ≤ R.length := subLen (by decide) (fun _ m => roots m)
  rw [two] at bad
  exact (by decide : ¬ 4 ≤ 2) bad

theorem missingTriple (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (nz : K ≠ 0) : ∃ t ∈ axes 1, ¬∃ x ∈ wires F, key x = K ∧ nib 1 x = nib 1 (row t) := by
  obtain ⟨A,f,sz,sup⟩ := encodeExcess (base F)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp (sz.trans n)
  let R := [nib 1 a, nib 1 (f K)]
  have root (x : Mask) (m : x ∈ base F) (k : key x = K) : nib 1 x ∈ R := by
    rcases sup x m with t|t
    · rw [List.mem_singleton.mp t]
      exact List.mem_cons_self
    rw [t,k]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact missingWithRoots p out (uniqueInput p out num z) rfl root h nz
end MC.Cut.Strip.Fold.Triad.Exterior
