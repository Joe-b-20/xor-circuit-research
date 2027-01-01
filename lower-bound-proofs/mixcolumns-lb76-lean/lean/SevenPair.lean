import SevenViews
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

theorem Twin.nonFace (q : Twin F r s u v X Y Z) (floor : Floor88) (len : F.length ≤ 77) :
    ¬Face r u v := by
  intro face
  have nu : u ≠ 7 := fun h => q.atR.2.1 (h ▸ face.1)
  obtain ⟨ρ,P,l,y,b,img,d,c⟩ := injectOne q.ok q.up nu q.ly
    (RankEdit.Pair.present q.ok q.ind.2.1) q.ind.2.1.1
  have fx : ρ X = X := l.outside _ (other q.up q.main.first nu q.main.x)
  have good {i : Nat} (x : Mask) (m : localTo i x) (a : i ∈ positions) : singleLane (ρ x) := by
    by_cases e : u = i
    · subst i
      have z : localTo u (ρ x) := by
        have t : ∀ r ∈ positions, ¬Portals.view r 7 → ∀ u ∈ positions, Portals.view r u →
            ∃ a ∈ positions, ∃ b ∈ positions, Portals.view a u ∧ Portals.view b u ∧
              Lens.window a &&& Lens.window b = stripe u := by native_decide
        obtain ⟨a,pa,b,pb,e,g,k⟩ := t _ q.atR.1 q.atR.2.1 _ q.up face.1
        have ha : seeAt a (ρ x) = ρ x := by rw [l.comm _ pa,viewLaw pa q.up m,if_pos e]
        have hb : seeAt b (ρ x) = ρ x := by rw [l.comm _ pb,viewLaw pb q.up m,if_pos g]
        unfold seeAt at ha hb;unfold localTo;bv_decide
      exact laneOf q.up z
    rw [l.outside _ (other q.up a e m)];exact laneOf a m
  have pure (x) (m : x ∈ (targets F r 7).map ρ) : singleLane x := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    rcases q.left mz with w|⟨_,w⟩
    · rcases q.atR.2.2 with e|e|e
      · rcases w.1 e with h|h
        · exact good z h (by decide)
        exact good z h (by decide)
      · exact good z (w.2.1 e) (by decide)
      exact good z (w.2.2 e) (by decide)
    rw [w,l.linear,y,l.outside Z (other q.up q.vp q.diff q.lz),
      show (0:Mask) ^^^ Z = Z by bv_decide]
    exact laneOf q.vp q.lz
  obtain ⟨Q,h,up,w,z⟩ := supplyList b pure
  rw [List.length_map] at z
  have n := q.dist.count q.main.nf
  rw [q.main.count] at n
  have brd : Border F ρ Q := by
    apply q.boundary l.toLin fx (fun _ m => w (List.mem_map_of_mem m))
    intro x m
    by_cases t : x ∈ (0:Mask)::stage F
    · rcases List.mem_cons.mp t with rfl|e
      · rw [l.zero];exact List.mem_cons_self
      exact up (img _ e)
    exact ((q.right m t).1 face).elim
  have save := save1 q.ok q.ind.2.1 y
  obtain ⟨R,e,k⟩ := account (N:=10) q.ok l.toLin h (fun _ m => up (img _ m))
    (q.ordered l.toLin) brd (single (ρ:=ρ) (fun x => up (d x))) (by omega)
  have := floor e;omega

/-- A block without a useful mask on stripe 1 or 2 can spend one
additional gate only when the physical circuit is already shorter. -/
def penalty (F : List Gate) := if Rich F then 0 else 1

theorem penaltyBudget (rich : Rich F ∨ F.length ≤ 76) (len : F.length ≤ 77) :
    F.length + penalty F ≤ 77 := by
  unfold penalty;split
  · exact len
  next h => have := rich.resolve_left h;omega

def leftCap (F : List Gate) (r : Nat) := if r = 2 then 5 + penalty F else 3

theorem Twin.buyLeft (q : Twin F r s u v X Y Z) (nf : ¬Face r u v)
    (b : Build [] P) (inc : stage F ⊆ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ targets F r 7 ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + leftCap F r := by
  have n := q.dist.count q.main.nf
  rw [q.main.count] at n
  have reg (x) (m : x ∈ targets F r 7) : NarrowR r x := (q.left m).resolve_right (fun e => nf e.1)
  by_cases eq : r = 2
  · rw [leftCap,if_pos eq,penalty]
    by_cases rich : Rich F
    · rw [if_pos rich,Nat.add_zero]
      obtain ⟨i,t,x,m,l,z⟩ := rich
      exact fiveForTwo b t n (fun x m => (reg _ m).1 eq) (fun _ => ⟨x,inc m,l,z⟩)
    rw [if_neg rich]
    exact preserveSix b (i:=1) (j:=2) (by decide) (by decide) (by omega)
      (fun _ m => (reg _ m).1 eq)
  rw [leftCap,if_neg eq]
  apply keepBoth b n
  rcases q.atR.2.2.resolve_left eq with h|h
  · exact ⟨4,by decide,fun _ m => (reg _ m).2.1 h⟩
  exact ⟨6,by decide,fun _ m => (reg _ m).2.2 h⟩

end Seven
end Triad
end
end MC.Cut.Strip.Fold
