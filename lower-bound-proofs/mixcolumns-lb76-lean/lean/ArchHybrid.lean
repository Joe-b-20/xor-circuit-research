import ArchMixed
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
namespace Bridge
theorem hybrid80 (p : Valid F) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r 7 X) (c : Band F s w Y) (nf : ¬Forked F r) (rich : Rich F)
    (h : w ≠ 7) : 80 ≤ F.length := by
  have y : Uniform F s w Y := ⟨c.pos,c.lane,c.st,c.ne,c.imports⟩
  have := mixedPrice p k b y nf rich h
  have := uniformCount p y
  have := c.count
  omega

theorem same80 (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = 2)
    (b : Band F r 7 X) (c : Band F 2 7 Y) (dis : apart r 2) (j : ¬Forked F r) (l : ¬Forked F 2)
    (k : simpleSide r 7 2 7) : (Rich F → 80 ≤ F.length) := by
  intro rich
  obtain ⟨o,q,sep,k,ak,nk⟩ := k
  have A := b.dist p o
  have D := c.dist p q
  have n : (needList F (targets F r 7)).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (A.count j) (Nat.le_of_eq b.count))
  have n' : (needList F (targets F 2 7)).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (D.count l) (Nat.le_of_eq c.count))
  obtain ⟨P,a,z⟩ := beginBuild p
  obtain ⟨Q,v,m,e⟩ := buyPair a n ⟨k,ak,by
    intro x u
    obtain ⟨g,y⟩ := List.mem_filter.mp u
    exact ((separatedTarget p h b c (.inr dis) o q sep g).resolve_left (of_decide_eq_true y)).2 k nk⟩
  obtain ⟨w,wd,w1,w2,w3,w4⟩ := rich
  obtain ⟨R,y,u,f,g⟩ := fiveForTwo v wd n' (by
    intro x im
    obtain ⟨g,_⟩ := List.mem_filter.mp im
    obtain ⟨y,u,n,i,a,e,l,rfl,neq,j,v,d,g⟩ := originTarget D g
    have k := geometry (r:=2) (t:=7) (.inr ⟨rfl,rfl⟩) a e v d
    change _ ∨ _ &&& stripe 2 = _ at k
    by_cases z : seeAt j y = y
    · unfold seeAt at z;unfold localTo seeAt;bv_decide
    have J := (h _ (known p v u n g z)).resolve_right d
    have H := bandGap p b u n v J g z
    have L := bandGap p c u n a e l neq
    have Z := dis j v J i a e
    have U := (viewLaw a b.pos b.lane).trans (if_neg (q _ a e))
    have eq : y = X := by unfold Flow.rest seeAt at H L U;have V := (viewLaw v c.pos c.lane).trans (if_neg (o _ v J));unfold seeAt at V;bv_decide
    exact (n (eq.symm ▸ b.st)).elim
    ) (fun _ => ⟨_,List.mem_cons_of_mem _ (v.cover w2),w3,w4⟩)
  have := directPrice p (insidePair p h A D)
    (outsidePair p h A D j l (covered y (m.trans u)) (covered y f)) y
  omega

theorem both7 (p : Valid F) (rich : Rich F)
    (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (a : r ∈ affected F) (d : s ∈ affected F) (ord : r < s)
    (b : Band F r 7 X) (c : Band F s 7 Y) (j : ¬Forked F r) (l : ¬Forked F s) :
    80 ≤ F.length := by
  apply Nat.le_of_not_gt;intro z
  obtain ⟨ρ,e⟩ := editExists p
  obtain ⟨u,v⟩ := zonePrice b c p k e
  have y := Ripple.stripeSavings p e b.pos (r:=r) (fun _ h => by rw [b.imports _ h];exact b.lane)
  rw [b.count] at y
  have A : ∀ r ∈ blocks, ∀ s ∈ blocks, r < s → hiddenGroup r 7 → hiddenGroup s 7 →
      10 ≤ capacity r 7 s 7 → r = 2 ∧ apart s 2 ∧ simpleSide s 7 2 7 := by native_decide
  obtain ⟨rfl,aa,bb⟩ := A _ (List.mem_filter.mp a).1 _ (List.mem_filter.mp d).1 ord
    (b.hiddenGroup' p) (c.hiddenGroup' p) (by omega)
  have := same80 p (fun _ m => (k _ m).symm) c b aa l j bb rich
  omega
end Bridge

end
end MC.Cut.Strip.Fold
