import TriSeven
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
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}
theorem preserveSix (b : Build F P) (s : i ∈ positions) (w : j ∈ positions)
    (l : I.length ≤ 3) (v : ∀ x ∈ I, localTo i x ∨ localTo j x) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ I ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 6 := by
  by_cases h : I.length ≤ 2
  · have k (x) (m : x ∈ I) : singleLane x :=
      (v _ m).elim (fun e => laneOf s e) (fun e => laneOf w e)
    obtain ⟨Q,c,inc,y,z⟩ := supplyList b k
    exact ⟨Q,c,inc,y,by omega⟩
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
      ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ [x,y,z] ⊆ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 6 := by
    obtain ⟨R,h,up,y,z,n⟩ := keepPair b s v w
    obtain ⟨Q,c,f,t1,t2⟩ := supplyOne h m
    exact ⟨Q,c,up.trans f,l.trans (by simp [f y,f z,t1]),by omega⟩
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


theorem Solo.supply (b : Solo F r ρ) (c : Build [] P) (m : a ∈ arrivals F r)
    (cost : (6 ≤ N ∧ (arrivals F r).length ≤ 3) ∨
      (5 ≤ N ∧ (arrivals F r).length ≤ 2 ∧ stage F ⊆ top P ∧ Rich F)) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (targets F r 7).map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + N := by
  let L := (targets F r 7).map ρ
  have h : L.length ≤ (arrivals F r).length := by
    simp only [L,List.length_map]
    exact b.q.count b.nf
  have d := (only7 b.q (List.mem_filter.mp (arrival.mp m).2.1).1 (arrival.mp m).2.2.1).2
  rcases cost with ⟨n,k⟩|⟨n,k,up,j,dis,u,v,l,z⟩
  · have y : ∃ i ∈ positions, ∃ j ∈ positions, ∀ x ∈ L, localTo i x ∨ localTo j x := by
      rcases d with d|d|d
      · exact ⟨1,by decide,2,by decide,fun _ m => (b.region m).1 d⟩
      · exact ⟨4,by decide,4,by decide,fun _ m => .inl ((b.region m).2.1 d)⟩
      exact ⟨6,by decide,6,by decide,fun _ m => .inl ((b.region m).2.2 d)⟩
    obtain ⟨i,s,j,t,e⟩ := y
    obtain ⟨Q,q,inc,f,g⟩ := preserveSix c s t (Nat.le_trans h k) e
    exact ⟨Q,q,inc,f,by omega⟩
  rcases d with d|d
  · obtain ⟨Q,q,inc,f,g⟩ := fiveForTwo c dis (Nat.le_trans h k) (fun _ m => (b.region m).1 d)
      (fun _ => ⟨u,up v,l,z⟩)
    exact ⟨Q,q,inc,f,by omega⟩
  have y : Together L := by
    rcases d with d|d
    · exact ⟨4,by decide,fun _ m => (b.region m).2.1 d⟩
    exact ⟨6,by decide,fun _ m => (b.region m).2.2 d⟩
  obtain ⟨Q,q,inc,f,g⟩ := keepBoth c (Nat.le_trans h k) y
  exact ⟨Q,q,inc,f,by omega⟩

theorem Solo.finishBudget {B : Nat} (b : Solo F r ρ) (c : Build [] P) (img : Images F P ρ) (d : Delta P ρ)
    (m : a ∈ arrivals F r)
    (cost : (6 ≤ N ∧ (arrivals F r).length ≤ 3) ∨
      (5 ≤ N ∧ (arrivals F r).length ≤ 2 ∧ stage F ⊆ top P ∧ Rich F))
    (h : Bundle.totalCost P + bill ρ + N ≤ kept F + B + (F.filter (freeMap F ρ)).length) :
    Charge F B := by
  obtain ⟨Q,q,inc,f,g⟩ := b.supply c m cost
  exact account b.q.ok b.lin q (fun _ v => inc (img _ v)) b.same (b.border f)
    (single (ρ:=ρ) (fun x => inc (d x))) (by omega)

theorem Solo.finish (b : Solo F r ρ) (c : Build [] P) (img : Images F P ρ) (d : Delta P ρ)
    (m : a ∈ arrivals F r)
    (cost : (6 ≤ N ∧ (arrivals F r).length ≤ 3) ∨
      (5 ≤ N ∧ (arrivals F r).length ≤ 2 ∧ stage F ⊆ top P ∧ Rich F))
    (h : Bundle.totalCost P + bill ρ + N ≤ kept F + 10 + (F.filter (freeMap F ρ)).length) :
    Charge F 10 := by
  exact b.finishBudget c img d m cost h

end Triad
end
end MC.Cut.Strip.Fold
