import TriLinear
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

theorem read (p : Valid F) (u : Foreign F X) (k : ρ X = 0) :
    ∃ g ∈ F.filter (freeMap F ρ), X = g.1 ∨ X = g.2 := by
  obtain ⟨n,r,a,m,h⟩ := u
  obtain ⟨e,t,_⟩ := arrival.mp m
  have f (z) (d : rawIn F a.1 z = X) : X = z :=
    d.symm.trans ((rawCases p (List.mem_filter.mp t).1 z).resolve_left
      (fun c => n (d.symm.trans c))).2
  have a1 := h.imp (f _) (f _)
  refine ⟨a.2,List.mem_filter.mpr ⟨e,decide_eq_true ⟨nonstage t,?_⟩⟩,a1⟩
  rcases a1 with h|h
  · exact .inl (h ▸ k)
  exact .inr (.inl (h ▸ k))

theorem save1 (p : Valid F) (u : Foreign F X) (k : ρ X = 0) :
    1 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,m,_⟩ := read p u k
  exact List.length_pos_of_mem m

theorem separate (p : Valid F) (s : t ∈ positions)
    (a : localTo t X) (d : localTo t Y) (e : X ≠ Y)
    (m : X ∈ stage F) (n : Y ∈ stage F)
    (k : g ∈ F.filter (freeMap F ρ)) (u : X = g.1 ∨ X = g.2) (v : Y = g.1 ∨ Y = g.2) :
    False := by
  obtain ⟨b,h⟩ := List.mem_filter.mp k
  apply (of_decide_eq_true h).1
  rcases u with rfl|rfl <;> rcases v with rfl|rfl
  · contradiction
  · apply keepAll b m n _ p.ok.1 p.fr
    apply laneOf s;unfold localTo at a d;unfold val;bv_decide
  · apply keepAll b n m _ p.ok.1 p.fr
    apply laneOf s;unfold localTo at a d;unfold val;bv_decide
  contradiction

theorem save3 (p : Valid F) (s : w ∈ positions) (a : localTo w Y) (d : localTo w Z)
    (u : Foreign F Y) (v : Foreign F Z) (k : Foreign F (Y ^^^ Z))
    (l : Lin ρ) (j : ρ Y = 0) (h : ρ Z = 0) :
    3 ≤ (F.filter (freeMap F ρ)).length := by
  obtain ⟨g,m,x⟩ := read p u j
  obtain ⟨b,n,y⟩ := read p v h
  obtain ⟨c,o,z⟩ := read p k (ρ:=ρ) (by rw [l.linear,j,h];rfl)
  have U := RankEdit.Pair.present p u
  have V := RankEdit.Pair.present p v
  have K := RankEdit.Pair.present p k
  have q : localTo w (Y ^^^ Z) := by unfold localTo at *;bv_decide
  have i := u.1;have i' := v.1;have i'' := k.1
  have gb : g ≠ b := fun e => separate p s a d (by bv_decide) U V m x (e.symm ▸ y)
  have gc : g ≠ c := fun e => separate p s a q (by bv_decide) U K m x (e.symm ▸ z)
  have bc : b ≠ c := fun e => separate p s d q (by bv_decide) V K n y (e.symm ▸ z)
  have nd : [g,b,c].Nodup := by simp [gb,gc,bc]
  apply subLen nd
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl <;> assumption
end Triad
end
end MC.Cut.Strip.Fold
