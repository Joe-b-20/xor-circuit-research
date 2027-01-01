import Relay93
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
variable {c : Point}
theorem tightFork (q : Good F c) (v : ∀ n, CanSave F (block c.i) n → n ≤ 3)
    (w : ForkAt F c.t (tip c)) :
    (∀ a ∈ preLoss F c, block a.1 = block c.i → Lens.entry F c.t a.1 a.2) ∧
    ∀ a ∈ laterLoss F c, block a.1 = block c.i → Sends F c.t (tip c) a := by
  obtain ⟨_,x,y,m,n,d⟩ := w
  have pre (a) (h : a ∈ preLoss F c) (b : block a.1 = block c.i) : a ∈ losses F c := by
    obtain ⟨k,l⟩ := List.mem_filter.mp h
    obtain ⟨e,z⟩ := of_decide_eq_true l
    exact List.mem_filter.mpr ⟨k,by simp [onBlock,b,Trail.dueHere,e,z]⟩
  have post (a) (h : a ∈ suffixLoss F c) : a ∈ losses F c := by
    obtain ⟨k,l⟩ := List.mem_filter.mp h
    obtain ⟨u,j⟩ := List.mem_filter.mp k
    obtain ⟨e,z⟩ := of_decide_eq_true j
    exact List.mem_filter.mpr ⟨u,by simp [onBlock,beq_iff_eq.mp l,Trail.dueHere,(q.dom _).2.2 _ e,z]⟩
  have sub : x::y::sources F c ⊆ losses F c := by
    refine List.cons_subset.mpr ⟨post _ (q.localSkip m),List.cons_subset.mpr ⟨post _ (q.localSkip n),?_⟩⟩
    intro a h
    exact pre a (prefixSubset q h) (of_decide_eq_true (List.mem_filter.mp h).2).1.2.1
  have dis (a) (h : a ∈ laterLoss F c) (k : a ∈ preLoss F c) : False :=
    (q.dom _).2.2 _ (of_decide_eq_true (List.mem_filter.mp h).2).1
      (of_decide_eq_true (List.mem_filter.mp k).2).1
  have nd : (x::y::sources F c).Nodup := List.nodup_cons.mpr
    ⟨fun h => (List.mem_cons.mp h).elim d (fun b => dis x (q.skipped m) (prefixSubset q b)),
      List.nodup_cons.mpr ⟨fun h => dis y (q.skipped n) (prefixSubset q h),(slotsDistinct q.ok).filter _⟩⟩
  have cap : (losses F c).length ≤ (bridgeSet F c).length + 3 := by
    have e := regionBill F (block c.i) (Trail.dueHere F c)
    change (losses F c).length + _ = _ at e
    apply Nat.le_of_not_gt;intro big
    have := v 4 ⟨_,rfl,q.planOK,by rw [q.region];omega⟩
    omega
  have all : losses F c ⊆ x::y::sources F c := by
    intro a h
    apply Classical.byContradiction;intro k
    have b := subLen (List.nodup_cons.mpr ⟨k,nd⟩) (List.cons_subset.mpr ⟨h,sub⟩)
    have := endCount q;have := q.bridgesBound
    simp only [List.length_cons] at b;omega
  constructor
  · intro a h b
    rcases List.mem_cons.mp (all (pre _ h b)) with rfl|z
    · exact (dis _ (q.skipped m) h).elim
    rcases List.mem_cons.mp z with rfl|z
    · exact (dis _ (q.skipped n) h).elim
    exact (of_decide_eq_true (List.mem_filter.mp z).2).2
  intro a h b
  rcases List.mem_cons.mp (all (post _ (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr b⟩))) with rfl|z
  · exact m
  rcases List.mem_cons.mp z with rfl|z
  · exact n
  exact (dis _ h (prefixSubset q z)).elim

theorem regionalUniform (q : Good F c) (v : ∀ n, CanSave F (block c.i) n → n ≤ 3)
    (w : ForkAt F c.t (tip c)) (m : a ∈ arrivals F (block c.i)) :
    (signal F a).getLsbD c.t := by
  obtain ⟨h,u,o,y⟩ := arrival.mp m
  by_cases e : a.2 ∈ Trail.front F c a.1
  · obtain ⟨t,j⟩ := bitOf y
    exact (portBit q.ok h u).mpr ((tightFork q v w).1 a
      (List.mem_filter.mpr ⟨slot h u,decide_eq_true ⟨e,lostEntry q.ok ((portBit q.ok h u).mp j)⟩⟩) o)
  apply Classical.byContradiction;intro ne
  have n := Bool.eq_false_iff.mpr ne
  have k : a.2 ∈ Trail.back F c a.1 := by
    rw [q.decomp a.1] at h
    exact (List.mem_append.mp h).resolve_right e
  have l := (tightFork q v w).2
  have y1 : ¬Trail.needed F c a.1 a.2 := by
    rcases quiet (c:=c) q.ok m n with ⟨_,_,z⟩|⟨_,_,z⟩ <;> simp [Trail.needed,z]
  have s := l a (List.mem_filter.mpr ⟨slot h u,decide_eq_true ⟨k,y1⟩⟩) o
  obtain ⟨mk,b,st⟩ := childFacts q m n s
  obtain ⟨d,z⟩ := successor q.ok mk
  apply noSibling q s st z
  refine l d (List.mem_filter.mpr ⟨slot z.1 z.2.1,decide_eq_true ⟨childBack q u k z,?_⟩⟩) ((inRegion z).trans o)
  have y2 : Trail.image c d.1 (val a.2) = 0 := by
    have eq := placedView (val a.2) (nonstage u) d.1
    rw [z.2.2.2.2] at eq
    simpa only [Trail.image,Flow.shift,Flow.rest,Trail.offset,inRegion z,eq] using b
  rcases z.2.2.2.1 with e|e <;> rw [e] at y2 <;> simp [Trail.needed,y2]


end
end MC.Cut.Strip.Fold
