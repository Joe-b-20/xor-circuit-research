import SpanToll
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
/-- With these keys on the shelf, every completion has the extra unit of cost. -/
def ticket (D : BitVec 16) (x y : Nib) (c : Nat) :=
  priceCheck D x y 0 c 12 ∧ member D 5 ∧ member D 10 ∧
    ∀ d : Dict, MC.Cut.inside x d → MC.Cut.inside y d → MC.Cut.inside 5 d → MC.Cut.inside 10 d →
      MC.Cut.inside (x ^^^ y) d →
      MC.Cut.inside (nib 7 (mid (Replay.spread 7 x) (Replay.spread 7 y) c (Replay.spread 7 5))) d →
      3 + L Kind.diag d ≤ MC.Cut.cost d

instance (D : BitVec 16) (x y : Nib) (c : Nat) : Decidable (ticket D x y c) := by
  unfold ticket MC.Cut.inside;infer_instance

theorem sell (u : residueCase D f v 15) : ∃ c, ticket D f v c := by
  obtain ⟨rfl,_,h⟩ := u
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨0x4546,by native_decide⟩
  · exact ⟨0x1313,by native_decide⟩
  · exact ⟨0x2323,by native_decide⟩
  · exact ⟨0x1616,by native_decide⟩

def expensive (P : Bundle.Plan) :=
  3 + L Kind.diag (Bundle.W P 7) ≤ MC.Cut.cost (Bundle.W P 7)

theorem expensiveOf {c : Nat} (z : Two F X Y)
    (w : ticket (book F 7) (nib 7 X) (nib 7 Y) c)
    (d : Installed F P (dispatch X Y c)) (k : X ^^^ Y ∈ top P)
    (g : Build F Q) (inc : top P ⊆ top Q) : expensive Q := by
  obtain ⟨_,m5,m10,H⟩ := w
  have s : 7 ∈ positions := by decide
  have w5 : Replay.spread 7 5 ∈ stage F :=
    (List.mem_cons.mp ((index F 7 5).mp m5)).resolve_left (by decide)
  have w10 : Replay.spread 7 10 ∈ stage F :=
    (List.mem_cons.mp ((index F 7 10).mp m10)).resolve_left (by decide)
  have one (x) (m : x ∈ top Q) : MC.Cut.inside (nib 7 x) (Bundle.W Q 7) := by
    have l := booked 7 m
    unfold top at l;rw [Back.bookUnit] at l;exact l
  have old (x) (m : x ∈ stage F) := one _ (List.mem_cons_of_mem _ (g.cover m))
  have f := old _ w5
  have h := old _ w10
  rw [show nib 7 (Replay.spread 7 5) = 5 by decide] at f
  rw [show nib 7 (Replay.spread 7 10) = 10 by decide] at h
  have p := one _ (inc k)
  rw [nibXor] at p
  apply H _ (old _ (foreignInfo z.good z.a).1) (old _ (foreignInfo z.good z.b).1) f h p
  rw [spreadEq s z.laneX,spreadEq s z.laneY]
  exact one _ (inc (d 3 (by decide) _ w5))
theorem finish89 {S : Nat → Word} (b : Build F P) (e : expensive P) (l : ∀ i ∈ positions, S i ⊆ Bundle.stock P i)
    (k : ∀ i ∈ positions, Makes (S i) i (B i)) :
    89 ≤ Bundle.totalCost P + (positions.map B).sum := by
  have u (i : Nat) : ∃ K : List Gate, i ∈ positions →
      containsAll (S i) K ∧ K.length ≤ B i ∧
      primary (col i) ⊆ K.map val ++ S i := by
    by_cases s : i ∈ positions
    · obtain ⟨K,w⟩ := k i s;exact ⟨K,fun _ => w⟩
    exact ⟨[],fun v => (s v).elim⟩
  let A := fun i => Classical.choose (u i)
  let Q : Bundle.Plan := ⟨P.root,fun i => A i ++ P.run i⟩
  have w (i) : (P.run i).map val ⊆ (Q.run i).map val := by
    simp only [Q,List.map_append];exact fun _ h => List.mem_append_right _ h
  have z (i) : Bundle.supply P i ⊆ Bundle.supply Q i :=
    extSupply (P:=P) (Q:=Q) (List.Subset.refl _) w i
  have t (i) (s : i ∈ positions) :
      S i ⊆ (P.run i).map val ++ Bundle.supply Q i := by
    intro x m
    exact List.mem_append.mpr ((List.mem_append.mp (l _ s m)).imp_right (fun u => z i u))
  have v : Bundle.Valid Q := by
    refine ⟨b.wf,b.fr,?_,?_⟩
    · intro i s
      exact appendRuns (Bundle.monoRun (b.ready i s) (z i))
        (Bundle.monoRun ((Classical.choose_spec (u i) s).1) (t i s))
    intro i s x m
    change x ∈ List.map val (A i ++ P.run i) ++ Bundle.supply Q i
    rw [List.map_append,List.append_assoc]
    exact List.mem_append.mpr ((List.mem_append.mp
      ((Classical.choose_spec (u i) s).2.2 m)).imp_right fun h => t i s h)
  have y (L : List Nat) (a : L ⊆ positions) :
      (L.map (Bundle.size Q)).sum ≤ (L.map (Bundle.size P)).sum + (L.map B).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨s,d⟩ := List.cons_subset.mp a
      have e : (A i).length ≤ B i := (Classical.choose_spec (u i) s).2.1
      have h := ih d
      have z : Bundle.size Q i = (A i).length + Bundle.size P i := List.length_append
      simp only [List.map_cons,List.sum_cons,z];omega
  have h := Bundle.cost89seven v e
  have := y _ (List.Subset.refl _)
  unfold Bundle.totalCost at h ⊢
  change 89 ≤ kept P.root + _ at h;omega
end SpanX

end
end MC.Cut.Strip.Fold
