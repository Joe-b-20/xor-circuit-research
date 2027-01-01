import SpanZones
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
theorem threeKeys (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s) (u : Uniform F r t X)
    (v : Port F s (plane Y T)) (a : j ∈ positions) : Patch F ρ j (3 + damages ρ j) := by
  let I := stockFor F ρ j
  let K : List Gate := [(X,Y),(X,T),(X,Y ^^^ T)]
  have h : X ∈ I := onShelf _ _ _ (.inr u.st)
  have g (x) (w : plane Y T x) : x ∈ I := onShelf _ _ _ (List.mem_cons.mp (v.supplies _ w))
  have l : Y ∈ I := g Y (.inr (.inl rfl))
  have b : T ∈ I := g T (.inr (.inr (.inl rfl)))
  have c : Y ^^^ T ∈ I := g _ (.inr (.inr (.inr rfl)))
  have rdy : containsAll I K := by simp [K,containsAll,h,l,b,c]
  have z := projectedError p q e a (jointSpace (uniformPort u).space v.space) (by
    intro i g y
    rcases k _ (affectedOf p y.1) with d|d
    · exact ⟨_,0,(uniformPort u).atEntry _ (by rw [←d];exact y.1),v.space.zero,by simp⟩
    exact ⟨0,_,(uniformPort u).space.zero,v.atEntry _ (by rw [←d];exact y.1),by simp⟩)
  have s (x) (m : x ∈ wrong ρ j) : Harbor.diff ρ x ∈ K.map val ++ I := by
    obtain ⟨x,y,o,v,d⟩ := z x (List.mem_filter.mp m).1
    rw [d]
    rcases o with rfl|rfl
    · simpa using (show y ∈ K.map val ++ I from List.mem_append_right _ (g y v))
    rcases v with rfl|rfl|rfl|rfl <;> simp [K,val,h]
  exact byKeys (ρ:=ρ) (fun _ m => haveOutput p ρ a m) rdy s

theorem collideTriangle (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (k : ∀ i ∈ affected F, i = r ∨ i = s) (u : Uniform F r t X)
    (v : Bridge.Triangle F s) (d : collision r s) :
    73 + savings F ρ ≤ F.length := by
  obtain ⟨st,_,_,a,b,c,m,y⟩ := v
  have eq : signal F c = signal F a ^^^ signal F b := by bv_decide
  have w : Port F s (plane (signal F a) (signal F b)) := by
    refine ⟨planeSpace _ _,?_,?_⟩
    · intro x h;rcases h with h|h|h|h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (st a (by simp [m]))
      · exact List.mem_cons_of_mem _ (st b (by simp [m]))
      rw [←eq];exact List.mem_cons_of_mem _ (st c (by simp [m]))
    intro x n;simp only [m,List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr eq))
  let B := fun i => if i = 4 then 3 + damages ρ i else damages ρ i
  have z := e.price p (B:=B) (by
    intro i si;unfold B;split
    · exact threeKeys p q e k u w si
    next n =>
      have l := simplePatch p q e k (uniformPort u) w si (fun h => n h.2)
      have H (x) (m : x ∈ wrong ρ i) :
          Harbor.diff ρ x ∈ ([] : List Gate).map val ++ stockFor F ρ i :=
        onShelf _ _ _ (List.mem_cons.mp (l _ (List.mem_filter.mp m).1))
      simpa using byKeys (G:=[]) (fun _ t => haveOutput p ρ si t) True.intro H)
  have h : (positions.map B).sum = Ripple.changed ρ + 3 := by
    unfold Ripple.changed
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp [B];omega
  rw [h,splitBill p q e] at z
  unfold collision at d
  have x7 := focus7 p q e k (by omega) (by omega)
  have d := wrongSize ρ (by decide : 1 ∈ positions)
  have f := wrongSize ρ (by decide : 3 ∈ positions)
  have g := wrongSize ρ (by decide : 4 ∈ positions)
  omega
end SpanX

end
end MC.Cut.Strip.Fold
