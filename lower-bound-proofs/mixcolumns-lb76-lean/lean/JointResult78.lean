import JointCost
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor
theorem adjusted {b : Nat → Nat} (hw : dropHigh w) (s : w ∈ positions) (k : Build F P) (u : ∀ i ∈ positions, targetAt w i ≤
    newAt w (stage P.root) i + Bundle.size P i + 4 + b i) :
    84 ≤ Bundle.totalCost P + (positions.map b).sum := by
  have t (L : List Nat) (s : L ⊆ positions) :
      (L.map (targetAt w)).sum ≤ (L.map (newAt w (stage P.root))).sum +
        (L.map (Bundle.size P)).sum + 4*L.length + (L.map b).sum := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      have a := ih n;have y := u _ m
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  have y := t _ (List.Subset.refl _)
  rw [gross s,show positions.length = 8 by decide] at y
  have n : (positions.map (newAt w (stage P.root))).sum ≤ kept P.root :=
    Nat.le_trans (feesNew hw _) (stageInfo k.fr).2.2.2.2
  unfold Bundle.totalCost;omega


theorem refined (q : Duo F X Y w) (e : Rewrite F X Y ρ) (hw : dropHigh w)
    (yes : seenY F X Y) (even : ev (nib w Y))
    (k : Build F P) (h : ∀ x ∈ wires F, Have F P x (ρ x)) (s : i ∈ positions) :
    targetAt w i ≤ newAt w (stage P.root) i + Bundle.size P i + 4 + chargesFor F X Y w i := by
  have out (x) (m : x ∈ primary (col i)) : ρ x ∈ Bundle.stock P i :=
    (h _ (q.p.ok.2 _ (over _ s m))).localAt _ s (selected m)
  have r := k.ready i s
  have err (t : Nat) (l : t ∈ positions) := errAt q e s l
  have evw : ev (pert F X Y w i w) := by
    simpa only [pert,unitAt,if_neg q.nw,if_true,yMask,if_pos yes] using even
  have diff := (show ∀ i ∈ positions, prev i ≠ i by native_decide) i s
  by_cases d : i=w
  · subst i
    exact headCost q.pos hw diff evw (stageInfo k.fr).2.2.1 (Bundle.permits P hw) r out err
      (fun t _ => supplied q k _ t)
  by_cases z : prev i=w
  · subst w
    obtain ⟨a,b⟩ := (show ∀ j ∈ positions, dropHigh (prev j) → ¬dropHigh j ∧ ¬MC.Cut.extra j
      by native_decide) _ s hw
    unfold Bundle.stock at out
    rw [Bundle.plain _ a] at r out
    have v : newAt (prev i) (0::stage P.root) i = newAt (prev i) (stage P.root) i := by
      unfold newAt;rw [Back.bookUnit,Back.bookUnit]
    rw [←v]
    apply tailCost s a b diff evw (Back.purePlus k.fr) r out err
    intro t _; rw [Back.bookUnit];exact supplied q k _ t
  simpa only [targetAt,added,if_neg z,Nat.add_zero,newAt,adj,if_neg d,feeAt]
    using localBill q e k h s

theorem duo78 (q : Duo F X Y w) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro short
  obtain ⟨_,xx,yy,pair,even⟩ := tight77 q (by omega)
  have hw : dropHigh w := by simpa [dropHigh] using pair
  obtain ⟨ρ,e⟩ := existsRewrite (X:=X) (Y:=Y) q.p
  obtain ⟨P,k,h,a⟩ := e.allocation q
  have v := adjusted hw q.pos k (b:=chargesFor F X Y w)
    (fun i s => refined q e hw yy even k h s)
  have b := taxed q
  rw [if_pos xx,if_pos yy,if_pos ⟨hw,even⟩] at b
  omega

open Fold.Bridge
theorem mixed78 (p : Valid F) (a : Foreign F X) (b : Foreign F Y)
    (x : localTo 7 X) (s : w ∈ positions) (n : w ≠ 7) (y : localTo w Y)
    (evn : ¬dot15 (nib 7 X)) (k : ∀ z, Foreign F z → z=X ∨ z=Y) : 78 ≤ F.length :=
  duo78 (duoOf p a b x s n y evn k)

end
end MC.Cut.Strip.RankEdit.Pair
