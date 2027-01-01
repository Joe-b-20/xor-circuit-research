import RelayGeometry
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

theorem buyPair (b : Build F P) (n : I.length ≤ 2) (u : Together I) :
    ∃ Q, Build F Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  obtain ⟨i,s,v⟩ := u
  have e : ∃ x y : Mask, I ⊆ [x,y] ∧ x &&& stripe i = x ∧ y &&& stripe i = y := by
    revert n v
    match I with
    | [] => intro n v;exact ⟨0,0,by simp⟩
    | [x] => intro n v;exact ⟨x,x,by simp, v x (by simp), v x (by simp)⟩
    | [x,y] => intro n v;exact ⟨x,y,List.Subset.refl _,v x (by simp),v y (by simp)⟩
    | _::_::_::_ => intro n; simp at n
  obtain ⟨x,y,l,h,k⟩ := e
  obtain ⟨Q,d,a,c,w⟩ := pairSupply b s h k
  have q : [x,y] ⊆ top Q := by simp [a,c]
  exact ⟨Q,d,l.trans q,w⟩

def needList (F : List Gate) (I : Word) := I.filter fun x => decide (x ∉ stage F)
theorem covered (b : Build F P) (l : needList F I ⊆ top P) : I ⊆ top P := by
  intro x m
  by_cases k : x ∈ stage F
  · exact List.mem_cons_of_mem _ (b.cover k)
  exact l (List.mem_filter.mpr ⟨m,decide_eq_true k⟩)

theorem pairApart (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (d : X ≠ Y ∨ apart r s) (j : ¬Forked F r) (l : ¬Forked F s)
    (k : simpleSide r t s w) : 79 ≤ F.length := by
  obtain ⟨o,q,sep,k,ak,nk⟩ := k
  have A := b.dist p o
  have D := c.dist p q
  have n : (needList F (targets F r t)).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (A.count j) (Nat.le_of_eq b.count))
  have n' : (needList F (targets F s w)).length ≤ 2 :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_trans (D.count l) (Nat.le_of_eq c.count))
  obtain ⟨P,a,z⟩ := beginBuild p
  obtain ⟨Q,v,m,e⟩ := buyPair a n ⟨k,ak,by
    intro x u
    obtain ⟨g,y⟩ := List.mem_filter.mp u
    exact ((separatedTarget p h b c d o q sep g).resolve_left (of_decide_eq_true y)).2 k nk⟩
  obtain ⟨R,y,u,f,g⟩ := supplyList v (I:=needList F (targets F s w)) (by
    intro x i
    obtain ⟨g,y⟩ := List.mem_filter.mp i
    exact ((separatedTarget p (fun _ m => (h _ m).symm) c b (d.imp Ne.symm reverseApart) q o (reverseSep sep) g).resolve_left
      (of_decide_eq_true y)).1)
  have := directPrice p (insidePair p h A D)
    (outsidePair p h A D j l (covered y (m.trans u)) (covered y f)) y
  omega

theorem pairDirect (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Band F s w Y) (d : X ≠ Y) (j : ¬Forked F r) (l : ¬Forked F s)
    (k : simpleSide r t s w) : 79 ≤ F.length :=
  pairApart p h b c (.inl d) j l k

end
end MC.Cut.Strip.Fold
