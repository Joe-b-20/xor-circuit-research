import Joint49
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
open TwoHoles Core.Trim
open TwoGap.Shear (parity)
variable {K : Mask} {u : Nib}

private theorem unitTwoEntry (_p : Valid F) (_out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (m : g ∈ F.filter incoming) (h : nib 2 (edge g) ≠ 0) :
    nib 2 (edge g) ∈ ([1,2,4,8] : List Nib) := by
  have hit : ∃ i ∈ axes 2, (edge g).getLsbD i := by
    apply Classical.byContradiction
    intro no
    have n : ∀ i ∈ axes 2, (edge g).getLsbD i = false := by
      simpa only [not_exists,not_and,Bool.not_eq_true] using no
    simp [axes] at n
    apply h
    unfold nib
    bv_decide
  obtain ⟨i,mi,j⟩ := hit
  obtain ⟨w,_,e,_,r⟩ := u8 i (List.mem_append.mpr (.inr mi))
  rw [r _ m j,e]
  exact (show ∀ i ∈ axes 2, nib 2 (MC.unit i) ∈ ([1,2,4,8] : List Nib) by decide) _ mi

/-- The four weight-three nibbles cannot be unit increments. -/
private def threes : List Nib := [7,11,13,14]

/-- If u is the only odd projection, any even projection differing
from u by a triple must already occur at a root. -/
private theorem evenRoot (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (nz : K ≠ 0) (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u)
    (m : x ∈ wires F) (k : key x = K) (e : ¬ parity (nib 2 x))
    (t : u ^^^ nib 2 x ∈ threes) :
    ∃ y ∈ base F, key y = K ∧ nib 2 y = nib 2 x := by
  revert k e t
  apply ancestors (P := fun y => key y = K → ¬ parity (nib 2 y) → u ^^^ nib 2 y ∈ threes →
    ∃ w ∈ base F, key w = K ∧ nib 2 w = nib 2 y) p.ok.1 _ _ m
  · intro y j _ k _ _
    have vis : ¬quiet y := fun q => nz (k.symm.trans ((keyZero _).mp q))
    exact ⟨y,List.mem_append_right _ (List.mem_filter.mpr ⟨j,by simp [vis]⟩),k,rfl⟩
  intro g mg a b k e t
  by_cases i : incoming g
  · obtain ⟨l,r,_⟩ := edgeData i
    have kt := l.symm.trans k
    have eq : nib 2 (val g) ^^^ nib 2 (tail g) = nib 2 (edge g) := by
      rw [← nibXor,r]
    by_cases h : nib 2 (edge g) = 0
    · have j : nib 2 (val g) = nib 2 (tail g) := by bv_decide
      rw [j] at e t ⊢
      unfold tail at kt e t ⊢
      by_cases q : quiet g.1
      · rw [if_pos q] at kt e t ⊢
        exact b kt e t
      rw [if_neg q] at kt e t ⊢
      exact a kt e t
    have s := unitTwoEntry p out u8 (List.mem_filter.mpr ⟨mg,i⟩) h
    have o := (show ∀ v ∈ ([1,2,4,8] : List Nib), parity v by decide) _ s
    have ot : parity (nib 2 (tail g)) := by
      unfold TwoGap.Shear.parity at e o ⊢
      bv_decide
    obtain ⟨ma,mb⟩ := Flow.parents p mg
    have mt : tail g ∈ wires F := by unfold tail;split <;> assumption
    rw [one _ mt kt ot,BitVec.xor_comm] at eq
    rw [eq] at t
    exact ((show ∀ v ∈ ([1,2,4,8] : List Nib), v ∉ threes by decide) _ s t).elim
  have vis : ¬quiet (val g) := fun q => nz (k.symm.trans ((keyZero _).mp q))
  exact ⟨val g,List.mem_append_left _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨mg,by simp [vis,i]⟩)),k,rfl⟩

/-- With a unique odd projection, each row reveals an actual root. -/
theorem oddTripleOrigin (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (nz : K ≠ 0) (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u)
    (mg : g ∈ exits2 F) (ka : key g.1 = K) :
    ∃ y ∈ base F, key y = K ∧ nib 2 (val g) = u ^^^ nib 2 y := by
  have cover (x : Mask) (mx : x ∈ wires F) (kx : key x = K)
      (e : ¬ parity (nib 2 x)) (t : u ^^^ nib 2 x ∈ threes) :
      ∃ y ∈ base F, key y = K ∧ u ^^^ nib 2 x = u ^^^ nib 2 y := by
    obtain ⟨y,my,ky,eq⟩ := evenRoot p out u8 nz one mx kx e t
    exact ⟨y,my,ky,by rw [eq]⟩
  have tab : (primary (col 2)).map (nib 2) ⊆ threes := by native_decide
  have valid : val g ∈ primary (col 2) :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mg).2).1
  have m := tab (List.mem_map_of_mem valid)
  obtain ⟨ma,mb,_,_,k⟩ := fromExit p mg
  have kb := k.symm.trans ka
  have odd := (show ∀ r ∈ threes, parity r by decide) _ m
  rw [val,nibXor] at m odd ⊢
  by_cases j : parity (nib 2 g.1)
  · have even : ¬ parity (nib 2 g.2) := by
      unfold TwoGap.Shear.parity at j odd ⊢
      bv_decide
    rw [one _ ma ka j] at m ⊢
    exact cover _ mb kb even m
  have odd' : parity (nib 2 g.2) := by
    unfold TwoGap.Shear.parity at j odd ⊢
    bv_decide
  rw [one _ mb kb odd',BitVec.xor_comm] at m ⊢
  exact cover _ ma ka j m

/-- The four output triples force four distinct root projections if the
odd projection at K is unique. Thus at least three excess roots are needed. -/
theorem oneOddEffective (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (nz : K ≠ 0) (same : ∀ g ∈ exits2 F, key g.1 = K)
    (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u) :
    3 ≤ effective F := by
  obtain ⟨E,f,n,h⟩ := encodeExcess (collapse (base F))
  let Z := (f K :: E).map (fun x => u ^^^ nib 2 x)
  have sub : threes ⊆ Z := by
    intro r m
    have tab : threes ⊆ (primary (col 2)).map (nib 2) := by native_decide
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp (tab m)
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp (out mx)
    obtain ⟨y,my,ky,eq⟩ := oddTripleOrigin p out u8 nz one mg (same _ mg)
    obtain ⟨r,mr,kr,cut⟩ := coverage y my
    have e2 : nib 2 r = nib 2 y := by
      unfold nib
      unfold in12 stripe at cut
      bv_decide
    refine List.mem_map.mpr ⟨r,?_,by rw [e2,←eq]⟩
    rcases h r mr with v|v
    · exact List.mem_cons_of_mem _ v
    exact List.mem_cons.mpr (.inl (v.trans (congrArg f (kr.symm.trans ky))))
  have t : threes.length ≤ Z.length := subLen (by decide) (fun _ m => sub m)
  rw [show threes.length = 4 by rfl,show Z.length = E.length + 1 by simp [Z],n] at t
  unfold effective
  omega

theorem oneOddForcesThree (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (nz : K ≠ 0) (same : ∀ g ∈ exits2 F, key g.1 = K)
    (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u) :
    3 ≤ over F :=
  Nat.le_trans (oneOddEffective p out (uniqueInput p out num z) nz same one) (compareRepeats F).1

theorem noOneOdd (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1) (a : Concentrated F K)
    (one : ∀ x ∈ wires F, key x = K → parity (nib 2 x) → nib 2 x = u) : False := by
  have := oneOddForcesThree p out num z a.live a.atKey one
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
