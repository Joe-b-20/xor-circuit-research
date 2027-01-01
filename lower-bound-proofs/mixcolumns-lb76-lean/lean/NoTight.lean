import TightInject
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 1300000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}
theorem noisyGate (p : Valid F) (w : (plainCodes F).length = 2)
    (v : (Exterior.captured F shortRows).length = 0) (d : (directRows F).length = 0) :
    ∃ g ∈ F, val g ∈ shortRows ∧ Triple.quiet g.1 ∧ Triple.quiet g.2 ∧
      ∃ x ∈ noiseWires F, (x = g.1 ∨ x = g.2) := by
  apply Classical.byContradiction;intro no
  have h : 8 ≤ (Exterior.captured F shortRows).length + (directRows F).length +
      (strongSeries (plainCodes F)).length := by
    apply countOfCover p
    intro g j m a b
    have u : code (val g) ∈ goal := by rw [←goals];exact List.mem_map_of_mem m
    obtain ⟨e,f⟩ := Flow.parents p j
    have h : noise g.1 = false := by
      apply Bool.eq_false_iff.mpr;intro t
      have n1 : code g.1 = 0 := Classical.byContradiction fun i =>
        no ⟨g,j,m,a,b,g.1,isWire p e a t i,.inl rfl⟩
      have n2 : code g.2 = 0 := Classical.byContradiction fun i =>
        no ⟨g,j,m,a,b,g.2,isWire p f b ((noiseSame m).symm.trans t) i,.inr rfl⟩
      have q : code (val g) = 0 := by unfold val;rw [codeXor,n1,n2];rfl
      exact (show (0 : Code) ∉ goal by decide) (q ▸ u)
    have l : code g.1 ^^^ code (val g) = code g.2 := by unfold val;rw [codeXor];bv_decide
    have r : code g.2 ^^^ code (val g) = code g.1 := by unfold val;rw [codeXor];bv_decide
    have b' := (noiseSame m).symm.trans h
    rcases easyPlain p e a h with k|⟨k,n⟩ <;> rcases easyPlain p f b b' with j'|⟨j',i⟩
    · exact .inl (directEasy p m j k j')
    · exact .inr (strongHitSeries j' i u (by rw [r];exact easyAvail p k))
    · exact .inr (strongHitSeries k n u (by rw [l];exact easyAvail p j'))
    right;unfold val at u ⊢;rw [codeXor] at u ⊢
    exact strongPairSeries k j' u
  have := strongBound (plainCodes F) (by omega)
  omega

theorem shortComplement (p : Valid F) (j : g ∈ F) (m : val g ∈ shortRows)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2)
    (u : x ∈ noiseWires F) (w : x = g.1 ∨ x = g.2) :
    seeAt 2 x ∈ ((noiseWires F).erase x).map (seeAt 2) ∨ seeAt 2 x = val g ^^^ x := by
  have q := (wireIs u).2.1
  have z : seeAt 2 (val g) = 0 := beq_iff_eq.mp (List.all_eq_true.mp
    (show shortRows.all (fun t => seeAt 2 t == 0) by native_decide) _ m)
  have e : seeAt 2 (val g ^^^ x) = seeAt 2 x := by unfold seeAt at z ⊢;bv_decide
  have k : Triple.quiet (val g ^^^ x) := by
    rcases other w with h|h <;> rw [h] <;> assumption
  by_cases t : code (val g ^^^ x) = 0
  · right;rw [←e]
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,beq_iff_eq] at k
    unfold stripe at k
    unfold code nib at t
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide]
    unfold stripe;bv_decide
  left
  have s : val g ^^^ x ∈ wires F := by
    obtain ⟨l,r⟩ := Flow.parents p j
    rcases other w with h|h <;> rw [h] <;> assumption
  have n : noise (val g ^^^ x) := by
    have t' := noiseSame m
    rcases w with rfl|rfl <;> unfold val <;> unfold noise at q t' ⊢ <;> bv_decide
  have v : val g ^^^ x ≠ x := by
    have ne := of_decide_eq_true (List.all_eq_true.mp
      (show shortRows.all (fun t => decide (t ≠ 0)) by native_decide) _ m)
    bv_decide
  exact List.mem_map.mpr ⟨_,(List.mem_erase_of_ne v).mpr (isWire p s k n t),e⟩

theorem noTight (p : Valid F) (r : (rankRows (noisyCodes F)).length = 4)
    (l : (noisyCodes F).length = 4) (w : (plainCodes F).length = 2)
    (v : (Exterior.captured F shortRows).length = 0) (d : (directRows F).length = 0)
    (has : ∀ g ∈ F, val g ∈ primary (col 2) →
      g.1 ∈ noiseWires F ∨ g.2 ∈ noiseWires F) : False := by
  obtain ⟨g,j,m,a,b,x,u,h⟩ := noisyGate p w v d
  have sub : primary (col 2) ⊆ ((noiseWires F).erase x).map (seeAt 2) := by
    intro t k
    obtain ⟨f,y,rfl⟩ := TwoHoles.hasGate p k
    obtain ⟨z,o,c⟩ : ∃ z ∈ noiseWires F, z = f.1 ∨ z = f.2 := by
      rcases has _ y k with e|e
      · exact ⟨_,e,.inl rfl⟩
      exact ⟨_,e,.inr rfl⟩
    have e := lowProjection p y k (r.trans l.symm) o c
    by_cases n : z = x
    · subst z;rw [←e]
      rcases shortComplement p j m a b u h with t|t
      · exact t
      have q := early p j (other h)
      have q' := early p y (other c)
      have i : val f = val g ^^^ x := e.symm.trans t
      rw [←i] at q
      rw [show val f ^^^ x = val g by bv_decide] at q'
      omega
    exact List.mem_map.mpr ⟨z,(List.mem_erase_of_ne n).mpr o,e⟩
  have cnt := subLen (show (primary (col 2)).Nodup by native_decide) sub
  rw [show (primary (col 2)).length = 4 by decide,List.length_map,List.length_erase_of_mem u,
    wireLen,l] at cnt
  omega
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
