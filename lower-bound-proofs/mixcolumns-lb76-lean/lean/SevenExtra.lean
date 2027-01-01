import SevenOdd
import DropMixed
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

/-- The single stripe-seven operand of a mixed gate cannot be used on the
other side of the transfer. The other side would either see the operand
in full, or would hide exactly X. -/
theorem Twin.exclusive (q : Twin F r s u v X Y Z) (nf : ¬Face r u v)
    (m : g ∈ F) (a : i ∈ positions) (e : block i = r) (h : usedAt F i (val g)) :
    ¬Drop.Mixed F id s 7 g := by
  rintro ⟨_,j,b,f,l,_,x,o,n,kx,vx⟩
  change localTo 7 (seeAt j x) at kx
  change seeAt j x ≠ 0 at vx
  obtain ⟨u1,u2⟩ := q.ok.closed _ m i a h
  obtain ⟨v1,v2⟩ := q.ok.closed _ m j b l
  obtain ⟨w1,w2⟩ := parents q.ok m
  have wx : x ∈ wires F := by rcases o with rfl|rfl <;> assumption
  have ux : usedAt F i x := by rcases o with rfl|rfl <;> assumption
  have uj : usedAt F j x := by rcases o with rfl|rfl <;> assumption
  have invis := q.dist.invisible a e
  by_cases seen : seeAt i x = x
  · unfold localTo at kx;unfold seeAt at kx seen vx;bv_decide
  have p1 := ((q.rest a wx n ux seen).resolve_right (fun d => q.rs (e.symm.trans d.1))).2
  by_cases seen' : seeAt j x = x
  · rw [seen'] at kx
    have eq : x = X := by unfold localTo at kx;unfold Flow.rest seeAt at p1;bv_decide
    exact n (eq.symm ▸ q.main.st)
  have p2 := ((q.rest b wx n uj seen').resolve_left (fun d => q.rs (d.1.symm.trans f))).2
  exact nf (q.dual a b e p1 p2).1

def overlapStripe (s : Nat) := if s = 0 then 1 else 2

/-- For paired output blocks 0 and 3, an endpoint on the neighbouring
stripe comes from a gate already paid for when undoing stripe seven.
It is independent of all mixed-gate savings. -/
theorem Twin.discount (q : Twin F 2 s u v X Y Z) (nf : ¬Face 2 u v)
    (ss : s = 0 ∨ s = 3) :
    Together (targets F 2 7) ∨ ∃ g ∈ F,
      val g ∉ stage F ∧ ¬Drop.Mixed F id s 7 g ∧
      (∀ i, Active F id (val g) i → block i = s ∧ seeAt i (val g) = val g) ∧
      erase 7 (val g) ∈ targets F 2 7 := by
  by_cases good : ∃ x ∈ targets F 2 7, localTo (overlapStripe s) x ∧ x ≠ 0
  · right
    obtain ⟨x,m,kx,nx⟩ := good
    obtain ⟨y,w,n,i,a,e,h,l,o,j,b,k,z⟩ := originTarget q.dist m
    have y1 : seeAt i y ≠ y := fun f => o (l.trans f)
    have p1 := ((q.rest a w n h y1).resolve_right (fun d => q.rs (e.symm.trans d.1))).2
    have y2 : x ^^^ X = y := by unfold Flow.rest at p1;bv_decide
    have y3 : erase 7 y = x := (q.dist.mask a e w n h).symm.trans l.symm
    have aw : Across F y := ⟨_,a,_,b,h,z,fun eq => k (eq.symm.trans e)⟩
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right fun t =>
      n ((stageInfo q.ok.fr).1 t))
    refine ⟨g,mg,n,q.exclusive nf mg a e h,?_,y3.symm ▸ m⟩
    intro i act
    have ah : seeAt i (val g) = val g := act.2.2 aw
    have pp : overlapStripe s ∈ positions ∧ overlapStripe s ≠ 7 := by
      unfold overlapStripe;split <;> decide
    have vis := seePair act.1 pp.1 q.main.first kx q.main.x nx q.ind.1.1 pp.2 (by rw [y2,ah])
    have law : ∀ i ∈ positions, ∀ s ∈ [0,3], Portals.view i (overlapStripe s) →
      Portals.view i 7 → block i = s := by native_decide
    exact ⟨law _ act.1 _ (by simpa using ss) vis.1 vis.2,ah⟩
  left
  refine ⟨if s = 0 then 2 else 1,by split <;> decide,?_⟩
  intro x m
  by_cases nx : x = 0
  · simp [nx]
  have no : ¬localTo (overlapStripe s) x := fun t => good ⟨x,m,t,nx⟩
  have t := ((q.left m).resolve_right (fun d => nf d.1)).1 rfl
  unfold overlapStripe at no
  split at no
  · rw [if_pos (by assumption)];exact t.resolve_left no
  rw [if_neg (by assumption)];exact t.resolve_right no


theorem Twin.leftDeal (q : Twin F r s u v X Y Z) (nf : ¬Face r u v)
    (ss : s = 0 ∨ s = 3) (b : Build [] P) (inc : stage F ⊆ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ targets F r 7 ⊆ top Q ∧
    Bundle.totalCost Q ≤ Bundle.totalCost P + 5 + penalty F ∧
    (Bundle.totalCost Q ≤ Bundle.totalCost P + 4 + penalty F ∨ ∃ g ∈ F,
      val g ∉ stage F ∧ ¬Drop.Mixed F id s 7 g ∧
      (∀ i, Active F id (val g) i → block i = s ∧ seeAt i (val g) = val g) ∧
      erase 7 (val g) ∈ top Q) := by
  obtain ⟨Q,h,up,left,cost⟩ := q.buyLeft nf b inc
  unfold leftCap at cost
  by_cases e : r = 2
  · subst r
    rcases q.discount nf ss with all|⟨g,mg,n,v,w,t⟩
    · have n := q.dist.count q.main.nf
      rw [q.main.count] at n
      obtain ⟨R,j,k,l,c⟩ := keepBoth b n all
      exact ⟨R,j,k,l,by omega,.inl (by omega)⟩
    rw [if_pos rfl] at cost
    exact ⟨Q,h,up,left,by omega,.inr ⟨g,mg,n,v,w,left t⟩⟩
  rw [if_neg e] at cost
  exact ⟨Q,h,up,left,by omega,.inl (by omega)⟩

theorem Twin.has7 (q : Twin F r s u v X Y Z) (floor : Floor88)
    (len : F.length ≤ 77) (ek : 7 = shared s u v) (inc : stage F ⊆ top P) :
    ∃ a : Nib, a ∉ atoms4 ∧ spread 7 a ∈ top P := by
  have eq := spreadEq q.main.first q.main.x
  refine ⟨nib 7 X,?_,by rw [eq];exact inc q.main.st⟩
  intro m
  have z := (show ∀ a ∈ atoms4, ¬dot 15 a → spread 7 a = 0 by native_decide)
    _ m (q.even floor len ek.symm)
  exact q.ind.1.1 (eq.symm.trans z)

end Seven
end Triad
end
end MC.Cut.Strip.Fold
