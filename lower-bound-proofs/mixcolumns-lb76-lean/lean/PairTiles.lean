import RankEntry
import RankMatrix
import RankHigh
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
def Err (ρ : Mask → Mask) (j t : Nat) (u : Nib) :=
  ∀ x ∈ primary (col j), nib t (x ^^^ ρ x) = 0 ∨ nib t (x ^^^ ρ x) = u

theorem changeView (t j : Nat) (A : Board)
    (h : ∀ x ∈ primary A, nib t (x ^^^ ρ x) = 0 ∨ nib t (x ^^^ ρ x) = u) :
    ∃ v, MC.Cut.view t j (distort ρ A) = add u v (MC.Cut.view t j A) := by
  have cons (x y) (B : Board) : MC.Cut.view t j ((x,y)::B) =
      add (nib t x) (nib j y) (MC.Cut.view t j B) := by
    have c (a : Bool) : nib j (if a then y else 0) = if a then nib j y else 0 := by
      cases a <;> simp [nib0]
    simp only [MC.Cut.view,pull,List.foldr_cons,nibXor,c,add]
    generalize nib j y = z
    simp only [nib,Prod.mk.injEq];bv_decide
  induction A with
  | nil => exact ⟨0,by simp [add,distort]⟩
  | cons p B ih =>
    obtain ⟨v,e⟩ := ih (fun _ m => h _ (List.mem_cons_of_mem _ m))
    have c := h p.1 List.mem_cons_self
    rw [nibXor] at c
    change ∃ _, MC.Cut.view t j ((ρ p.1,p.2)::distort ρ B) = _
    rw [cons,cons,e]
    generalize MC.Cut.view t j B = M
    rcases c with c|c
    · exact ⟨v,by simp only [add,Prod.mk.injEq];bv_decide⟩
    exact ⟨v ^^^ nib j p.2,by simp only [add,Prod.mk.injEq];bv_decide⟩

theorem rateUp (k : Kind) (u : Nib) : Up (charge k u) := by
  intro a b c d s t
  apply growing k _ _ _ _ _ t
  bv_decide

def off (k : Kind) (u : Nib) :=
  if u = 0 then 0 else
    match k with
    | .diag => if ev u then 2 else 3
    | .first => if ev u then 3 else 4
    | .step => if ev u then 3 else 1
    | .start => if ev u then 2 else 0
    | .free => 4

def active (u : Nib) (w i : Nat) : Nib := if i = w then u else 0
theorem chargeIn (k : Kind) (u : Nib) (d e : Dict) (m : MC.Cut.inside u d) :
    charge k u d e = MC.Cut.Strip.price k d e := by rw [charge,show flag u ||| d = d from m];rfl

theorem bare (B : Board) (t j : Nat)
    (h : ∀ n, pull (distort ρ (col j)) n = pull B n)
    (e : Err ρ j t u) :
    ∃ v, mat (tile t j B) = add u v (MC.Cut.view t j (col j)) := by
  obtain ⟨v,k⟩ := changeView t j _ e
  refine ⟨v,?_⟩
  rw [see,← k];unfold MC.Cut.view;rw [h,h,h,h]
end
end MC.Cut.Strip.RankEdit.Pair
