import FoldBuild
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

def corner (r t : Nat) : Prop := (r = 0 ∧ t = 2) ∨ (r = 2 ∧ t = 7)
instance (r t : Nat) : Decidable (corner r t) := by unfold corner;infer_instance
def other (r : Nat) : Nat := if r = 0 then 7 else 2

theorem offCorner (h : corner r t) : ∀ i ∈ positions, block i = r → ¬Portals.view i t := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide

theorem geometry (h : corner r t) (s : i ∈ positions) (a : block i = r) (u : j ∈ positions)
    (d : block j ≠ r) :
    (Lens.window i &&& Lens.window j) &&& stripe 1 = Lens.window i &&& Lens.window j ∨
    (Lens.window i &&& Lens.window j) &&& stripe (other r) = Lens.window i &&& Lens.window j := by
  have k : ∀ r ∈ blocks, ∀ t ∈ positions, corner r t → ∀ i ∈ positions, block i = r →
      ∀ j ∈ positions, block j ≠ r →
      (Lens.window i &&& Lens.window j) &&& stripe 1 = Lens.window i &&& Lens.window j ∨
      (Lens.window i &&& Lens.window j) &&& stripe (other r) = Lens.window i &&& Lens.window j :=
    by native_decide
  exact k _ (a ▸ blockMem s) _ (by rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide) h _ s a _ u d

open Classical
theorem Net.twoLanes (q : Net F r t W) (h : corner r t) (m : x ∈ targets F r t) :
    localTo 1 x ∨ localTo (other r) x := by
  obtain ⟨g,y,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := List.mem_filter.mp y
  obtain ⟨n,⟨i,s,d,u⟩,j,w,c,v⟩ := (of_decide_eq_true b).1.1
  have z : val g ∈ wires F := tailVal (List.mem_map_of_mem a)
  rw [←q.mask s d z n u]
  have e := q.light w c z n v
  have k := geometry h s d w c
  unfold seeAt at e;unfold localTo seeAt;bv_decide

theorem supplySix (b : Build F P) (s : i ∈ positions) (w : j ∈ positions)
    (l : I.length ≤ 3) (v : ∀ x ∈ I, localTo i x ∨ localTo j x) :
    ∃ Q, Build F Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 6 := by
  by_cases h : I.length ≤ 2
  · have k (x) (m : x ∈ I) : singleLane x :=
      (v _ m).elim (fun e => laneOf s e) (fun e => laneOf w e)
    obtain ⟨Q,c,_,y,z⟩ := supplyList b k
    exact ⟨Q,c,y,by omega⟩
  have eq : ∃ x y z, I = [x,y,z] := by
    revert l h;match I with
    | [x,y,z] => exact fun _ _ => ⟨x,y,z,rfl⟩
    | [] | [_] | [_,_] => simp
    | _::_::_::_::_ => simp
  obtain ⟨x,y,z,rfl⟩ := eq
  have one (x) (a : localTo i x ∨ localTo j x) : singleLane x :=
    a.elim (fun e => laneOf s e) (fun e => laneOf w e)
  have pair {t : Nat} (a d e : Mask) (s : t ∈ positions) (v : localTo t a) (w : localTo t d)
      (l : [x,y,z] ⊆ [a,d,e]) (m : singleLane e) :
      ∃ Q, Build F Q ∧ [x,y,z] ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 6 := by
    obtain ⟨R,h,y,z,n⟩ := pairSupply b s v w
    obtain ⟨Q,c,f,t1,t2⟩ := supplyOne h m
    exact ⟨Q,c,l.trans (by simp [f y,f z,t1]),by omega⟩
  have x1 := v x (by simp);have y1 := v y (by simp);have z1 := v z (by simp)
  have ux := one x x1;have uy := one y y1;have uz := one z z1
  rcases x1 with a|a <;> rcases y1 with d|d <;> rcases z1 with e|e
  all_goals first
    | exact pair x y z s a d (by simp) uz
    | exact pair x y z w a d (by simp) uz
    | exact pair x z y s a e (by simp) uy
    | exact pair x z y w a e (by simp) uy
    | exact pair y z x s d e (by simp) ux
    | exact pair y z x w d e (by simp) ux

theorem Net.six (q : Net F r t W) (b : ¬Forked F r) (h : corner r t)
    (e : (arrivals F r).length ≤ 3) : 82 ≤ F.length := by
  obtain ⟨P,y,z⟩ := beginBuild q.prof.ok
  have s : other r ∈ positions := by unfold other;split <;> decide
  obtain ⟨Q,c,k,w⟩ := supplySix y (i:=1) (by decide) s (Nat.le_trans (q.count b) e)
    (fun _ => q.twoLanes h)
  have := q.price (i:=6) b c k (by omega)
  omega

end
end MC.Cut.Strip.Fold
