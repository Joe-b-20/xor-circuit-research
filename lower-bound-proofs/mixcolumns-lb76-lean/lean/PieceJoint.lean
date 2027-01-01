import PieceSignal
import DualSlice
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4700000
set_option maxRecDepth 6700
variable {t : Bool} {D : Test} {W U : Word} {F T L : Program} {B : Blocks}

def selected (t : Bool) (B : Blocks) (x : Mask) :=
  (B.filter fun p => signal t p.word x).length

theorem byGate {g : Gate} {x : Mask} (n : (gates B).Nodup)
    (r : ∀ p ∈ B, signal t p.word x = p.gates.contains g) :
    selected t B x = (gates B).count g := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    rw [gatesCons] at n ⊢
    obtain ⟨a,b,_⟩ := List.nodup_append.mp n
    specialize ih b (fun _ m => r _ (List.mem_cons_of_mem _ m))
    rw [List.count_append,a.count,← ih]
    unfold selected
    rw [List.filter_cons,r _ List.mem_cons_self]
    by_cases i : g ∈ p.gates <;> simp [i,Nat.add_comm]

theorem oddCount (t : Bool) (B : Blocks) (x : Mask) :
    signal t (words B) x = decide (selected t B x % 2 = 1) := by
  induction B with
  | nil => rfl
  | cons p B ih =>
    rw [wordsCons,signal,parity_append]
    change (signal t p.word x ^^ signal t (words B) x) = _
    rw [ih]
    unfold selected
    rw [List.filter_cons]
    cases h : signal t p.word x <;>
      apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem responds (q : Duality t F T U) (a : Additive D) :
    ∃ L, L.Sublist F ∧ L.length = mass (!t) T D ∧ Shows L (exposed t D) := by
  obtain ⟨L,m,n,f⟩ := slice q.recd a
  refine ⟨L,m,n.trans (q.bill D).symm,?_⟩
  intro x
  change seenAt x (L.flatMap eqn) = _
  rw [← f]
  by_cases h : x ∈ core t
  · apply Bool.eq_iff_iff.mpr
    simp only [exposed,support,List.contains_iff_mem,List.mem_filter,h,true_and]
  rw [away h,nullTest a];simp [exposed,support,h]

theorem jointRead (q : Duality t F T U) (a : Additive D)
    (r : Partition L (exposed t D) B) (j : L.Sublist F) :
    (∀ p ∈ B, 0 < p.word.length ∧
       (exposed t (signal t p.word)).Perm p.word ∧ mass (!t) T (signal t p.word) = p.gates.length) ∧
    (∀ x ∈ U, selected t B x = (D x).toNat) := by
  have s : exposed t D ⊆ core t := fun _ m => (List.mem_filter.mp m).1
  obtain ⟨tag,k,_,u⟩ := simultaneously q r s j
  constructor
  · intro p m
    have y := r.valid.1 _ m
    exact ⟨(u p m).1,exposedPiece y.nd (t := t) (fun _ i => s ((r.inside m).1 i)) y.zero,(u p m).2.1⟩
  intro x m
  rw [k] at m
  obtain ⟨g,i,rfl⟩ := List.mem_map.mp m
  have n := r.onGates.nodup_iff.mpr (j.nodup (gatesND q.fr))
  have b := byGate (B := B) (t := t) (g := g) (x := tag g) n
    (fun p l => (u p l).2.2 _ i)
  rw [n.count] at b
  obtain ⟨_,_,_,z,f⟩ := boundaryCode q a
  have c := recover r.valid.2 (t := t) (fun _ h => s (r.onWords.mem_iff.mp h))
    ((xx_perm (r.onWords.trans f.symm)).trans z) a r.onWords
  have y := oddCount t B (tag g)
  rw [c] at y
  rw [y,b]
  split <;> decide

#print axioms MC.Pieces.jointRead
end MC.Pieces
