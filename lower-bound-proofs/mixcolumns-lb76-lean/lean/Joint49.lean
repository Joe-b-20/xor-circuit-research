import KeySaving
import MissingTriple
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
variable {K : Mask}

structure Concentrated (F : List Gate) (K : Mask) : Prop where
  live : K ≠ 0
  pair : ∃ x ∈ base F, ∃ y ∈ base F, key x = K ∧ key y = K ∧ x ≠ y
  displaced : ∃ x ∈ base F, ∃ y ∈ base F, key x = K ∧ key y = K ∧ (x ^^^ y) &&& in12 ≠ 0
  atKey : ∀ g ∈ exits2 F, key g.1 = K
  through : focus F K
  each : ∀ i ∈ axes8, entryBit F K i
  read : 7 ≤ (hotReads F K).length
  ports : 6 ≤ (F.filter (hotPort K)).length

theorem concentrateDirect (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (n : effective F = 1) : ∃ K, Concentrated F K := by
  obtain ⟨K,d,f⟩ := oneRepeatProfile n
  have same : ∀ g ∈ exits2 F, key g.1 = K := fun _ m => oneKey p out u8 f m
  have rows : ∀ x ∈ primary (col 2), ∃ g ∈ exits2 F, val g = x ∧ key g.1 = K := by
    intro x m
    obtain ⟨g,t,e⟩ := List.mem_map.mp (out m)
    exact ⟨g,t,e,same _ t⟩
  have all := allBitsFromRowsOf p rows (fun _ => directRead p u8) n
  have h : focus F K := by
    intro g m j
    obtain ⟨i,u,r⟩ := someOn12 j
    exact separate u8 u ⟨g,m,rfl,r⟩ (all i u)
  have dis : disagreement F := by
    apply Classical.byContradiction
    intro s
    obtain ⟨a,ma,ea⟩ := List.mem_map.mp (out (show row 2 ∈ _ by decide))
    obtain ⟨b,mb,eb⟩ := List.mem_map.mp (out (show row 10 ∈ _ by decide))
    obtain ⟨c,mc,ec⟩ := List.mem_map.mp (out (show row 18 ∈ _ by decide))
    apply threeDisagreeIf p (fun _ e i mi => directRead p u8 e i
      (List.mem_append.mpr (.inr mi))) ma mb mc (by rw [ea,eb];decide)
      (by rw [ea,ec];decide) (by rw [eb,ec];decide)
    intro g _ x mx y my j k
    apply Classical.byContradiction
    exact fun neq => s ⟨_,⟨x,mx,y,my,j.trans k.symm,rfl⟩,neq⟩
  obtain ⟨_,⟨x,mx,y,my,e,rfl⟩,v⟩ := dis
  have q := (f _ mx _ my e v).1
  have ne : x ≠ y := by intro a; simp [a] at v
  exact ⟨K,fanNotZero p.ok h,⟨x,mx,y,my,q,e.symm.trans q,ne⟩,⟨x,mx,y,my,q,e.symm.trans q,v⟩,same,h,all,
    fanSeven p.ok h,fanHotBound p.ok h⟩

theorem concentrate (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 1) : ∃ K, Concentrated F K :=
  concentrateDirect p out (uniqueInput p out num z) n

theorem doubleRead (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1) (a : Concentrated F K) :
    ∃ t ∈ axes 1, 2 ≤ ((keyReads F K).filter (chi t)).length := by
  obtain ⟨t,m,d⟩ := missingTriple p out num z n a.through a.live
  apply Classical.byContradiction;intro j
  apply d (chiTriples p.ok a.through _ t m)
  intro i u
  exact Nat.le_of_not_gt fun k => j ⟨i,u,k⟩

/-- One repeat and fifteen entries cost an extra charged gate beyond
the bound that counts the repeated projection only once. -/
theorem tightCharge (p : Valid F)
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    34 ≤ (F.filter charged).length ∧ ∃ K, Concentrated F K := by
  obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
  obtain ⟨K,a⟩ := concentrate p out num z n
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.pair
  obtain ⟨t,m,r⟩ := doubleRead p out num z o a
  have le := chargeRead p (chiCharacter m) a.through a.live mx my e q ne
  rw [chiVisible m] at le
  exact ⟨by omega,K,a⟩

private theorem joint49Valid (p : Valid F) : 49 ≤ visible F + (F.filter aux2).length := by
  by_cases low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16
  · have a := (tightCharge p low).1
    have := (exactJoint p.ok low).1
    rw [split_charge] at a
    have := Seventh.counts F
    unfold visible
    omega
  have := overVisible32 p.ok
  omega

/-- Every two-input XOR implementation, with no assumptions on depth,
helper values, cancellations, minimality or the ordering of the outputs. -/
theorem joint49 (ok : Computes F) : 49 ≤ visible F + (F.filter aux2).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have a : visible G ≤ visible F := (s.filter _).length_le
  exact Nat.le_trans (joint49Valid (F:=G) ⟨h,c⟩) (Nat.add_le_add a (s.filter aux2).length_le)
#print axioms joint49
end MC.Cut.Strip.Fold.Triad.Exterior
