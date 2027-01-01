import Unsaturated
import SixFormation
namespace MC.Cut.Strip.Fold.Triad.Six
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Physical Classical
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y : Mask} {g : Gate} {i : Nat}

def thinRoute (F : List Gate) (i : Nat) (H : Word) (g : Gate) :=
  privateAt F i g && !H.contains (val g)

theorem thinRun (p : Valid F) (u : i ∈ positions) (z : ¬dropHigh i) (H : Word) :
    containsAll (H ++ stage F) (F.filter (thinRoute F i H)) ∧
    primary (col i) ⊆ (F.filter (thinRoute F i H)).map val ++ (H ++ stage F) := by
  have eq := (boxInfo (stage F) i F).2.1
  rw [if_neg z] at eq
  have got : ∀ G : List Gate, ∀ x ∈ wires G, usedAt F i x →
      x ∈ (G.filter (thinRoute F i H)).map val ++ (H ++ stage F) := by
    intro G x h a
    by_cases b : x ∈ H ++ stage F
    · exact List.mem_append.mpr (.inr b)
    have n : x ∉ stage F := fun t => b (List.mem_append.mpr (.inr t))
    have k : x ∉ H := fun t => b (List.mem_append.mpr (.inl t))
    rcases List.mem_append.mp h with d|d
    · obtain ⟨g,m,rfl⟩ := List.mem_map.mp d
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨m,by simp [thinRoute,privateAt,a,eq,n,k]⟩)))
    exact (n ((stageInfo p.fr).1 d)).elim
  refine ⟨?_,fun x m => got _ x (p.ok.2 _ ((Zones.zoneSeeds _ u).2.2 m)) (selected m)⟩
  suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
      containsAll (H ++ stage F) (G.filter (thinRoute F i H)) from this _ (List.Subset.refl _) p.ok.1
  intro G
  induction G with
  | nil => exact fun _ _ => True.intro
  | cons k G ih =>
    intro sub w
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp w
    rw [List.filter_cons];split
    next h =>
      obtain ⟨d,e⟩ := p.closed _ a _ u (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      exact ⟨got G _ l d,got G _ r e,ih b s⟩
    exact ih b s

/-- Previous-stripe pure gates are available for free when accounting
for the ten unavoidable gates needed in the current stripe. -/
theorem tenThin (p : Valid F) (u : i ∈ positions) (z : ¬dropHigh i) (H : Word)
    (m : ∀ x ∈ H, singleLane x ∧ nib i x = 0) :
    10 ≤ (F.filter (thinRoute F i H)).length + Joint.paid F i := by
  obtain ⟨w,o⟩ := thinRun p u z H
  have pure : ∀ x ∈ H ++ stage F, Pure x := by
    intro x h
    rcases List.mem_append.mp h with a|a
    · exact singleOK (m _ a).1
    exact (stageInfo p.fr).2.2.1 _ a
  have eq : MC.Cut.book i (H ++ stage F) = MC.Cut.book i (stage F) := by
    suffices ∀ L : Word, L ⊆ H → MC.Cut.book i (L ++ stage F) = MC.Cut.book i (stage F) from this H (List.Subset.refl _)
    intro L
    induction L with
    | nil => simp
    | cons x L ih =>
      intro q
      obtain ⟨a,b⟩ := List.cons_subset.mp q
      change flag (nib i x) ||| MC.Cut.book i (L ++ stage F) = _
      rw [(m _ a).2,ih b,show flag 0 = 0 by decide];simp
  obtain ⟨r,⟨k⟩⟩ := Back.pack u pure w o (Nat.le_refl _)
  have c := k.cf
  have y := k.size
  have h := (Bundle.Stage.tables (MC.Cut.book i (H ++ stage F))).1
  have d := (Bundle.Stage.tables (MC.Cut.book (prev i) (H ++ stage F))).2.1
  have v := (Back.rights r).1
  have p1 := k.ae
  have p2 := k.be
  have cost := Bundle.entryPrice p.fr u
  rw [←eq] at cost
  dsimp only at p1 p2
  omega

def pieces : Word := (primary (col 6)).map (fun x => x &&& stripe 6)

theorem allPieces (p : Valid F) (h : Tight F) : pieces ⊆ wires F := by
  intro x m
  obtain ⟨x,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,t,rfl⟩ := hasGate p a
  obtain ⟨l,r⟩ := Flow.parents p t
  obtain ⟨c,d⟩ := Core.inputsNonzero p.ok.1 p.fr t
  have tab : (primary (col 6)).all (fun t => decide (t &&& stripe 5 ≠ 0 ∧
      t &&& (stripe 5 ||| stripe 6) = t)) := by native_decide
  obtain ⟨n,s⟩ := of_decide_eq_true (List.all_eq_true.mp tab _ a)
  by_cases z : g.1 &&& stripe 5 = 0
  · have k := splitFinal (x:=g.2) p h r l d c (by rw [BitVec.xor_comm];exact a)
      (by unfold val at n;bv_decide)
    rw [show val g &&& stripe 6 = g.1 by unfold val at *;unfold stripe at *;bv_decide]
    exact l
  have k := splitFinal p h l r c d a z
  rw [show val g &&& stripe 6 = g.2 by unfold val at *;unfold stripe at *;bv_decide]
  exact r

end
end MC.Cut.Strip.Fold.Triad.Six
