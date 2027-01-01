import TwoConcentration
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
variable {K : Mask} {u v : Nib}

def missingPlane (F : List Gate) (K : Mask) (u v : Nib) :=
  ∀ i ∈ axes8, ¬entryBit F K i → columnSig i ∈ [u,v,u ^^^ v]

private def packFour (a b c d : Bool) : Nib :=
  BitVec.ofBool d ++ BitVec.ofBool c ++ BitVec.ofBool b ++ BitVec.ofBool a

theorem concentratedPlane (p : Valid F)
    (out : primary (col 2) ⊆ (exits2 F).map val) (n : effective F = 2)
    (same : ∀ g ∈ exits2 F, key g.1 = K) : ∃ u v : Nib, missingPlane F K u v := by
  obtain ⟨s,t,h⟩ := twoRootSpan n
  have lift (x : Mask) (mx : x ∈ primary (col 2)) :
      ∃ a b : Bool, ∀ i ∈ axes8, ¬entryBit F K i →
        x.getLsbD i = ((a && s.getLsbD i) ^^ (b && t.getLsbD i)) := by
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp (out mx)
    obtain ⟨u,mu,v,mv,y,w,c⟩ := keyExit p m
    rw [same _ m] at c
    have d (i : Nat) (mi : i ∈ axes8) (e : ¬entryBit F K i) :
        (val g).getLsbD i = ((u ^^^ v) &&& in12).getLsbD i := by
      rw [bitOn12 mi]
      exact Classical.byContradiction fun no => e (c i no)
    rcases h _ ⟨u,mu,v,mv,y.trans w.symm,rfl⟩ with r|r|r|r
    · exact ⟨false,false,fun i mi e => by simp [d _ mi e,r]⟩
    · exact ⟨true,false,fun i mi e => by simp [d _ mi e,r]⟩
    · exact ⟨false,true,fun i mi e => by simp [d _ mi e,r]⟩
    exact ⟨true,true,fun i mi e => by simp [d _ mi e,r]⟩
  obtain ⟨a,u,ha⟩ := lift (row 2) (by decide)
  obtain ⟨b,v,hb⟩ := lift (row 10) (by decide)
  obtain ⟨c,w,hc⟩ := lift (row 18) (by decide)
  obtain ⟨d,q,hd⟩ := lift (row 26) (by decide)
  refine ⟨packFour a b c d,packFour u v w q,?_⟩
  intro i m e
  have nz : columnSig i ≠ 0 :=
    (show ∀ j ∈ axes8, columnSig j ≠ 0 by decide) _ m
  unfold columnSig at nz ⊢
  rw [ha _ m e,hb _ m e,hc _ m e,hd _ m e] at nz ⊢
  cases x : s.getLsbD i <;> cases y : t.getLsbD i
  · simp [x,y] at nz
  · simp [packFour]
  · simp [packFour]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  right;right
  unfold packFour
  bv_decide

theorem sixPlane (h : sixThrough F K) : ∃ u v : Nib, missingPlane F K u v := by
  obtain ⟨j,_,k,_,w⟩ := h
  refine ⟨columnSig j,columnSig k,?_⟩
  intro i m e
  by_cases a : i = j
  · simp [a]
  by_cases b : i = k
  · simp [b]
  exact (e (w i m a b)).elim

/-- The column signatures not entering at K belong to a single
two-dimensional binary span, with the zero signature omitted. -/
theorem twoPlane (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) : ∃ K : Mask, ∃ u v : Nib, missingPlane F K u v := by
  rcases twoConcentration p out num z n with ⟨K,_,same⟩|⟨K,h⟩
  · exact ⟨K,concentratedPlane p out n same⟩
  exact ⟨K,sixPlane h⟩

def planeOutside (u v : Nib) (j : Nat) :=
  (axes j).filter fun i => ![u,v,u ^^^ v].contains (columnSig i)

theorem planeSizes : ∀ u v : Nib,
    let A := planeOutside u v 1
    let B := planeOutside u v 2
    A ⊆ axes 1 ∧ B ⊆ axes 2 ∧ (A ++ B).Nodup ∧
      2 ≤ A.length ∧ 2 ≤ B.length ∧ (A.length = 2 → B.length = 4) ∧
      5 ≤ (A ++ B).length := by native_decide

theorem planeEntry (h : missingPlane F K u v) :
    ∀ i ∈ planeOutside u v 1 ++ planeOutside u v 2, entryBit F K i := by
  intro i m
  have f (mi : i ∈ axes8) (e : ¬columnSig i ∈ [u,v,u ^^^ v]) : entryBit F K i :=
    Classical.byContradiction fun t => e (h _ mi t)
  rcases List.mem_append.mp m with j|j
  · obtain ⟨r,s⟩ := List.mem_filter.mp j
    exact f (List.mem_append.mpr (.inl r)) (by simpa using s)
  obtain ⟨r,s⟩ := List.mem_filter.mp j
  exact f (List.mem_append.mpr (.inr r)) (by simpa using s)

/-- Five distinct coordinates enter the same key, with at least two on
each stripe. If only two on stripe 1 are forced, all four on stripe 2 are. -/
theorem fiveEntries (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) :
    ∃ (K : Mask) (A B : List Nat),
      A ⊆ axes 1 ∧ B ⊆ axes 2 ∧ (A ++ B).Nodup ∧
      2 ≤ A.length ∧ 2 ≤ B.length ∧ (A.length = 2 → B.length = 4) ∧
      5 ≤ (A ++ B).length ∧ ∀ i ∈ A ++ B, entryBit F K i := by
  obtain ⟨K,u,v,h⟩ := twoPlane p out num z n
  obtain ⟨a,b,d,s,t,r,e⟩ := planeSizes u v
  exact ⟨K,_,_,a,b,d,s,t,r,e,planeEntry h⟩
end MC.Cut.Strip.Fold.Triad.Exterior
