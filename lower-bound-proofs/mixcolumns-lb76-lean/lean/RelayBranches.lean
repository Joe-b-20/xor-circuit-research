import RelayBroad
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
variable {w : Nat} {X Y : Mask}

theorem orderedZones (p : Valid F) (l : F.length ≤ 77)
    (b : Band F r t X) (c : Band F s w Y) (a : r ∈ affected F) (d : s ∈ affected F)
    (lt : r < s) (k : ∀ i ∈ affected F, i = r ∨ i = s) (ne : X ≠ Y) :
    (r,s,t,w) ∈ remaining := by
  have tx := b.pos
  have ty := c.pos
  obtain ⟨cap,_⟩ := needFour b c p k ne l
  have inRows : (r,s,t,w) ∈ rows :=
    List.mem_flatMap.mpr ⟨r,(List.mem_filter.mp a).1,List.mem_flatMap.mpr
      ⟨s,(List.mem_filter.mp d).1,List.mem_flatMap.mpr ⟨t,tx,List.mem_map.mpr ⟨w,ty,rfl⟩⟩⟩⟩
  have f : (r,s,t,w) ∈ feasible := List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨inRows,by simp [lt,b.hiddenGroup' p,c.hiddenGroup' p]⟩,decide_eq_true cap⟩

  have same : t = w → r = 2 ∧ s = 6 ∧ t = 7 := by
    intro eq
    have list := sizes.2.2.2.2.1
    have w1 : (r,s,t,w) ∈ [(2,6,7,7)] := by rw [←list];exact List.mem_filter.mpr ⟨f,beq_iff_eq.mpr eq⟩
    simp at w1;omega
  have last : t = 7 ∨ w = 7 := by
    by_cases o : t = 7
    · exact .inl o
    by_cases e : w = 7
    · exact .inr e
    exact (Nat.not_le_of_gt (show F.length < 78 by omega) (ordinaryPair p b c k ne (fun y => o (same y).2.2) o e)).elim
  have x1 : (r,s,t,w) ∈ remaining :=
    List.mem_filter.mpr ⟨f,Bool.or_eq_true_iff.mpr (last.imp beq_iff_eq.mpr beq_iff_eq.mpr)⟩
  exact x1

theorem hybrid77 (p : Valid F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (nf : ¬Forked F r) (o : Hidden r t)
    (tw : t ≠ w) (h : w ≠ 7) :
    77 ≤ F.length ∧ (atoms4.contains (nib w Y) → 78 ≤ F.length) ∧
    (F.length = 77 → (targets F r t).length = 2) := by
  obtain ⟨f,u,v⟩ := c.choose p h
  have q : Hybrid F r t s w X Y f := ⟨p,b,c,k,o,tw,u⟩
  obtain ⟨P,a,z⟩ := beginBuild p
  obtain ⟨Q,d,_,m,j⟩ := supplyList a (I:=(targets F r t).map (project w Y f)) (by
    intro x y
    obtain ⟨_,u,rfl⟩ := List.mem_map.mp y
    obtain ⟨g,h,n,i,s,e,l,rfl,_,j,v,o,w⟩ := originTarget q.zone u
    rw [←commutes c.pos c.lane f s]
    exact Flow.overlap s v (fun z => o (z.symm.trans e)) (q.clear v o h n w))
  rw [List.length_map] at j
  have := q.price nf d m
  have := q.discount
  have := q.zone.count nf
  have := b.count
  unfold fee at v;split at v <;> refine ⟨by omega,fun h => by first | contradiction | omega,fun _ => by omega⟩

/-- Independent of routed cost and of the presence of a fork on the other side. -/
theorem twoBands (p : Valid F) (l : F.length ≤ 77)
    (b : Band F r t X) (c : Band F s w Y) (a : r ∈ affected F) (d : s ∈ affected F)
    (e : r ≠ s) (k : ∀ i ∈ affected F, i = r ∨ i = s) (nf : ¬Forked F r) :
    X ≠ Y ∧ ((r,s,t,w) ∈ remaining ∨ (s,r,w,t) ∈ remaining) ∧ Forked F s ∧
    (w ≠ 7 → F.length = 77 ∧ t = 7 ∧ ¬atoms4.contains (nib w Y) ∧ (targets F r t).length = 2) := by
  have ne : X ≠ Y := by
    intro z
    have q : Global F t X := by
      refine ⟨p,b.st,b.pos,b.lane,b.ne,?_⟩
      intro i y m
      rcases k _ (affectedOf p m) with h|h
      · rw [h] at m;exact b.imports _ m
      rw [h] at m;exact (c.imports _ m).trans z.symm
    have := q.twoBlocks e (Nat.le_of_eq b.count.symm) (Nat.le_of_eq c.count.symm);omega
  have rows : (r,s,t,w) ∈ remaining ∨ (s,r,w,t) ∈ remaining := by
    rcases Nat.lt_or_gt_of_ne e with y|y
    · exact .inl (orderedZones p l b c a d y k ne)
    exact .inr (orderedZones p l c b d a y (fun _ m => (k _ m).symm) (Ne.symm ne))
  have geo : simpleSide r t s w ∨ simpleSide s w r t ∨ alternate r t s w ∨ alternate s w r t := by
    rcases rows with h|h
    · exact geometry22 _ h
    have z : simpleSide s w r t ∨ simpleSide r t s w ∨ alternate s w r t ∨ alternate r t s w :=
      geometry22 _ h
    rcases z with y|y|y|y
    · exact .inr (.inl y)
    · exact .inl y
    · exact .inr (.inr (.inr y))
    exact .inr (.inr (.inl y))
  refine ⟨ne,rows,?_,?_⟩
  · apply Classical.byContradiction;intro v
    rcases geo with z|z|z|z
    · have := pairDirect p k b c ne nf v z;omega
    · have := pairDirect p (fun _ m => (k _ m).symm) c b (Ne.symm ne) v nf z;omega
    · have := pairAlternate p k b c nf z;omega
    have := pairAlternate p (fun _ m => (k _ m).symm) c b v z;omega
  intro y
  have last : t = 7 := by
    rcases rows with h|h <;> have z := (List.mem_filter.mp h).2 <;> simp [y] at z <;> exact z
  have o : Hidden r t := by
    rw [last]
    have z : ∀ i ∈ positions, ∀ j ∈ positions, block i = block j → ¬Portals.view i 7 →
        ¬Portals.view j 7 := by native_decide
    have h := b.hiddenGroup' p
    rw [last] at h
    obtain ⟨i,u,v⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at v
    exact fun _ j d => z _ u _ j (v.1.trans d.symm) (by simp [v.2])
  obtain ⟨u,v,g⟩ := hybrid77 p k b c nf o (by omega) y
  exact ⟨by omega,last,fun h => by have := v h;omega,g (by omega)⟩

end
end MC.Cut.Strip.Fold
