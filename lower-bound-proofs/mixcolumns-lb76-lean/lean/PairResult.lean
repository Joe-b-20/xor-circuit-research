import PairTax
import PairAlloc
import PairInputs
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

theorem supplied (q : Duo F X Y w) (k : Build F P) (i t : Nat) :
    MC.Cut.inside (pert F X Y w i t) (book t (stage P.root)) := by
  have z (t : Nat) : MC.Cut.inside 0 (book t (stage P.root)) := by
    have a := booked t (List.mem_cons_self (a:=(0 : Mask)) (l:=stage P.root))
    rw [Back.bookUnit] at a; simpa [nib0] using a
  unfold pert unitAt
  split
  next a =>
    subst t;unfold xMask;split
    · exact booked _ (k.cover q.ax)
    exact (show MC.Cut.inside (nib 7 0) (book 7 (stage P.root)) by simpa [nib0] using z 7)
  split
  next a =>
    subst t;unfold yMask;split
    · exact booked _ (k.cover q.ay)
    simpa [nib0] using z w
  exact z _

theorem localBill (q : Duo F X Y w) (e : Rewrite F X Y ρ)
    (k : Build F P) (h : ∀ x ∈ wires F, Have F P x (ρ x)) (s : i ∈ positions) :
    billAt i ≤ feeAt (stage P.root) i + Bundle.size P i + 4 + chargesFor F X Y w i := by
  have out (x) (m : x ∈ primary (col i)) : ρ x ∈ Bundle.stock P i :=
    (h _ (q.p.ok.2 _ (over _ s m))).localAt _ s (selected m)
  have r := k.ready i s
  have err (t : Nat) (l : t ∈ positions) := errAt q e s l
  unfold chargesFor Bundle.size
  by_cases d : dropHigh i
  · exact upper s d (stageInfo k.fr).2.2.1 (Bundle.permits P d) r out err (fun t _ => supplied q k _ t)
  unfold Bundle.stock at out
  rw [Bundle.plain _ d] at r out
  have a : feeAt (0::stage P.root) i = feeAt (stage P.root) i := by
    unfold feeAt;rw [Back.bookUnit,Back.bookUnit]
  rw [←a]
  apply low s d (Back.purePlus k.fr) r out err
  intro t _; rw [Back.bookUnit];exact supplied q k _ t

theorem duoBound (q : Duo F X Y w) :
    83 ≤ F.length + (if seenX F X Y 7 then 1 else 0) +
      (if seenY F X Y then (if dropHigh w ∧ ev (nib w Y) then 5 else 4) else 0) := by
  obtain ⟨ρ,e⟩ := existsRewrite (X:=X) (Y:=Y) q.p
  obtain ⟨P,k,h,a⟩ := e.allocation q
  have v := RankEdit.total k (b:=chargesFor F X Y w) (fun i s => localBill q e k h s)
  have b := taxed q
  omega

theorem duo77 (q : Duo F X Y w) : 77 ≤ F.length := by
  have h := duoBound q
  split at h <;> split at h <;> try split at h
  all_goals omega

open Fold.Bridge
/-- No bound on the number of times either operand is read. -/
theorem mixed77 (p : Valid F) (a : Foreign F X) (b : Foreign F Y)
    (x : localTo 7 X) (s : w ∈ positions) (n : w ≠ 7) (y : localTo w Y)
    (evn : ¬dot15 (nib 7 X)) (k : ∀ z, Foreign F z → z=X ∨ z=Y) : 77 ≤ F.length :=
  duo77 (duoOf p a b x s n y evn k)

theorem tight77 (q : Duo F X Y w) (l : F.length ≤ 77) :
    F.length = 77 ∧ seenX F X Y 7 ∧ seenY F X Y ∧ (w=1 ∨ w=4) ∧ ev (nib w Y) := by
  have h := duoBound q
  have v : seenX F X Y 7 ∧ seenY F X Y ∧ (dropHigh w ∧ ev (nib w Y)) := by
    split at h <;> split at h <;> try split at h
    all_goals first | omega | solve_by_elim | exact ⟨by assumption,by assumption,by assumption⟩
  exact ⟨Nat.le_antisymm l (duo77 q),v.1,v.2.1,by simpa [dropHigh] using v.2.2.1,v.2.2.2⟩

end
end MC.Cut.Strip.RankEdit.Pair
