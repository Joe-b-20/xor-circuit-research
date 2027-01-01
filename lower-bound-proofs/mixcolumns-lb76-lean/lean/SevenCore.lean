import TriConnect
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
namespace Seven
variable {w s u v : Nat} {X Y Z : Mask} {a d : Spot} {f : Nib} {N : Nat}

structure Twin (F : List Gate) (r s u v : Nat) (X Y Z : Mask) : Prop where
  ok : Valid F
  main : Cases F r s 7 X
  dist : District F r 7
  rs : r ≠ s
  up : u ∈ positions
  vp : v ∈ positions
  diff : u ≠ v
  ly : localTo u Y
  lz : localTo v Z
  ind : RankEdit.Pair.three F X Y Z
  inc : ∀ a ∈ arrivals F s, Portals.signal F a = Y ^^^ Z

theorem Twin.atR (q : Twin F r s u v X Y Z) :
    r ∈ positions ∧ ¬Portals.view r 7 ∧ (r = 2 ∨ r = 5 ∨ r = 6) := by
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [q.main.count];decide)
  obtain ⟨_,j,k,_⟩ := arrival.mp m
  have w := (List.mem_filter.mp j).1
  obtain ⟨e,h⟩ := only7 q.dist w k
  exact ⟨e ▸ w,e ▸ (q.dist.outside _ w k),h⟩

theorem Twin.rest (q : Twin F r s u v X Y Z)
    (a : i ∈ positions) (m : x ∈ wires F) (n : x ∉ stage F) (h : usedAt F i x)
    (k : seeAt i x ≠ x) :
    (block i = r ∧ Flow.rest i x = X) ∨ (block i = s ∧ Flow.rest i x = Y ^^^ Z) := by
  have nz : Flow.rest i x ≠ 0 := by unfold Flow.rest;bv_decide
  have one (T : Mask) (c : ∀ b ∈ arrivals F (block i), Portals.signal F b = T) :
      Flow.rest i x = T := by
    have l : Space (fun x => x = 0 ∨ x = T) := ⟨.inl rfl,by intro x y d e;bv_decide⟩
    exact (Portals.span q.ok l (fun b v => .inr (c b v)) _ a rfl _ m h n).resolve_left nz
  by_cases e : block i = r
  · exact .inl ⟨e,one _ (e.symm ▸ q.main.left)⟩
  by_cases f : block i = s
  · exact .inr ⟨f,one _ (f.symm ▸ q.inc)⟩
  exact (nz (one 0 (fun b v => ((q.main.cov _ _ v).elim e f).elim))).elim

theorem Twin.blind (q : Twin F r s u v X Y Z) (a : i ∈ positions)
    (h : Flow.rest i x = Y ^^^ Z) : ¬Portals.view i u ∧ ¬Portals.view i v := by
  have l := stripeApart q.up q.vp q.diff
  have y := q.ly;have z := q.lz
  have ny := q.ind.2.1.1;have nz := q.ind.2.2.1.1
  have ne : Y ≠ Z := by unfold localTo at y z;bv_decide
  have o : seeAt i Y ^^^ seeAt i Z = 0 := by unfold Flow.rest seeAt at *;bv_decide
  rw [viewLaw a q.up y,viewLaw a q.vp z] at o
  split at o <;> split at o <;> first | exact ⟨by assumption,by assumption⟩ | exfalso;bv_decide

theorem Twin.ordered (q : Twin F r s u v X Y Z) (l : Lin ρ) : Aligned F ρ := by
  intro x m n i a j b h k e
  have same {i j} (a : i ∈ positions) (b : j ∈ positions) (e : block i = block j)
      (h : usedAt F i x) (o : seeAt i x ≠ x) (g : seeAt j x = x) : False := by
    rcases q.rest a m n h o with ⟨t,_⟩|⟨_,t⟩
    · have w := (only7 q.dist a t).1.trans (only7 q.dist b (e.symm.trans t)).1.symm
      exact o (w.symm ▸ g)
    have y := q.blind a t
    have z : seeAt j (Y ^^^ Z) = Y ^^^ Z := by unfold Flow.rest seeAt at *;bv_decide
    have c := seePair b q.up q.vp q.ly q.lz q.ind.2.1.1 q.ind.2.2.1.1 q.diff z
    exact (crossing _ a _ b _ q.up _ q.vp q.diff y.1 y.2 c.1 c.2).1 e
  rw [l.comm _ a,l.comm _ b];apply congrArg ρ
  by_cases o : seeAt i x = x
  · rw [o];exact Eq.symm (Classical.byContradiction fun z => same b a e.symm k z o)
  have v1 : seeAt j x ≠ x := fun z => same a b e h o z
  rcases q.rest a m n h o with ⟨aa,u1⟩|⟨aa,u1⟩ <;>
    rcases q.rest b m n k v1 with ⟨bb,v2⟩|⟨bb,v2⟩
  · unfold Flow.rest at u1 v2;bv_decide
  · exact (q.rs (aa.symm.trans (e.trans bb))).elim
  · exact (q.rs (bb.symm.trans (e.symm.trans aa))).elim
  unfold Flow.rest at u1 v2;bv_decide

def Face (r u v : Nat) := Portals.view r u ∧ Portals.view r v

theorem isolated : ∀ i ∈ positions, ∀ j ∈ positions, ∀ u ∈ positions, ∀ v ∈ positions,
    ¬Portals.view i 7 → u ≠ v → Portals.view i u → Portals.view i v →
    (Portals.view j u → Portals.view j v → j = i) ∧
    (¬Portals.view j u → ¬Portals.view j v → Lens.window i &&& Lens.window j = 0) := by
  native_decide

theorem sides
    (nx : x ≠ 0) (ny : y ≠ 0) (m : Flow.rest i z = x) (n : Flow.rest j z = y)
    (h : Flow.rest i y ≠ x) (l : Flow.rest j x = 0 ∨ Flow.rest j x = x) :
    seeAt i y = y ∧ seeAt j x = x := by
  unfold Flow.rest seeAt at *;bv_decide

theorem Twin.dual (q : Twin F r s u v X Y Z)
    (a : i ∈ positions) (b : j ∈ positions) (e : block i = r)
    (m : Flow.rest i x = X) (n : Flow.rest j x = Y ^^^ Z) :
    Face r u v ∧ seeAt i x = Y ^^^ Z ∧ seeAt j x = X := by
  have xi := RankEdit.Pair.present q.ok q.ind.1
  have yi := RankEdit.Pair.present q.ok q.ind.2.1
  have zi := RankEdit.Pair.present q.ok q.ind.2.2.1
  have ny := q.ind.2.1.1;have nz := q.ind.2.2.1.1
  have nx := q.ind.1.1
  have ind := q.ind.2.2.2
  unfold Portals.plane at ind
  have z : Flow.rest i (Y ^^^ Z) ≠ X := by
    rw [restXor];have := splitStage q.ok a yi;have t := splitStage q.ok a zi;bv_decide
  obtain ⟨y,w⟩ := sides q.ind.1.1 (by bv_decide) m n z (splitStage q.ok b xi)
  have r1 := seePair a q.up q.vp q.ly q.lz ny nz q.diff y
  have h := q.blind b n
  have h1 := (isolated _ a _ b _ q.up _ q.vp (q.dist.outside _ a e) q.diff
    r1.1 r1.2).2 h.1 h.2
  refine ⟨(only7 q.dist a e).1 ▸ r1,?_⟩
  unfold Flow.rest at m n;unfold seeAt at m n y w ⊢;bv_decide

end Seven
end Triad
end
end MC.Cut.Strip.Fold
