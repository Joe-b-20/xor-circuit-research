import SevenResult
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

def evenPlan : List Gate :=
  let L : List (Nib × Nib) := [(1,2),(1,4),(1,8),(2,4),(2,8),(4,8),(3,12)]
  L.map fun t => (spread 7 t.1,spread 7 t.2)

theorem evenCheck :
    readyList (0::inputs) evenPlan ∧ evenPlan.length = 7 ∧
    ∀ a : Nib, dot 15 a → bill (project 7 (spread 7 a) 15) ≤ 4 ∧
    ∀ b : Nib, project 7 (spread 7 a) 15 (spread 7 b) ∈ evenPlan.map val ++ (0 : Mask)::inputs := by
  native_decide

theorem Twin.even (q : Twin F r s u v X Y Z) (floor : Floor88)
    (len : F.length ≤ 77) (eq : shared s u v = 7) : ¬dot 15 (nib 7 X) := by
  intro odd
  let ρ := project 7 X 15
  have p := q.ok
  have lin : Lin ρ := linearProj q.main.first q.main.x 15
  have kill : ρ X = 0 := by unfold ρ project;rw [if_pos odd];bv_decide
  obtain ⟨P,b,m,c⟩ := start p
  obtain ⟨ready,num,e⟩ := evenCheck
  obtain ⟨Q,w,inc,use,rate⟩ := runList b (inputTop b) ready
  have cost := e _ odd
  rw [spreadEq q.main.first q.main.x] at cost
  have bill4 : bill ρ ≤ 4 := cost.1
  have local7 (x : Mask) (h : localTo 7 x) : ρ x ∈ top Q := by
    have j := cost.2 (nib 7 x);rw [spreadEq q.main.first h] at j
    exact use j
  have img : Images F Q ρ := by
    intro x a
    by_cases z : nib 7 x = 0
    · have v : ρ x = x := off z
      rw [v];exact inc (m a)
    exact local7 x ((stageInfo p.fr).2.2.1 _ a _ q.main.first z)
  have back : Delta Q ρ := by
    intro x;unfold ρ project;split
    · rw [show x ^^^ X ^^^ x = X by bv_decide];exact inc (m q.main.st)
    rw [show x ^^^ x = 0 by bv_decide];exact List.mem_cons_self
  have cut : Border F ρ Q := by
    intro g mg _ i a x side n ac ne
    obtain ⟨l,r1⟩ := parents p mg
    obtain ⟨u1,u2⟩ := p.closed _ mg _ a.1 a.2.1
    have mx : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
    have h : usedAt F i x := by rcases side with rfl|rfl <;> assumption
    by_cases s1 : block i = s
    · rw [lin.comm _ a.1] at ne ⊢
      by_cases st : seeAt i x ∈ (0:Mask)::stage F
      · rcases List.mem_cons.mp st with e|e
        · rw [e,lin.zero];exact List.mem_cons_self
        exact img _ e
      have o : seeAt i x ≠ x := fun k => ne (congrArg ρ k)
      have z : splitUse F s id (seeAt i x) := ⟨_,a.1,s1,_,mx,n,h,ac,o,rfl⟩
      have f := (q.right z st).2.2.1;rw [eq] at f
      exact local7 _ f
    exact (ne (lin.fit p (fun _ b => by
      have k := (q.main.cov _ _ b).resolve_right s1
      rw [q.main.left _ (k ▸ b),kill]) a.1 rfl mx n h)).elim
  have save := Nat.le_trans q.main.readers (buyerCost kill)
  obtain ⟨R,v0,c0⟩ := account (N:=9) p lin w img (q.ordered lin) cut (single back) (by omega)
  have := floor v0;omega

end Seven
end Triad
end
end MC.Cut.Strip.Fold
