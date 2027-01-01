import PairEdit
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

open Fold.Bridge
theorem fromOmit (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (a : x=g.1 ∨ x=g.2) (o : omitArm F g x) : Foreign F x := by
  obtain ⟨j,u,e,d⟩ := paidOmission p n o
  have k := (List.mem_filter.mp u).1
  have z : Flow.incoming F j g ≠ 0 := by
    intro h
    have v : rawIn F j g.1 = rawIn F j g.2 := by unfold Flow.incoming at h;bv_decide
    have b : rawIn F j g.1 ≠ 0 := by rcases a with rfl|rfl <;> bv_decide
    obtain ⟨s,l⟩ := (rawCases p k g.1).resolve_left b
    obtain ⟨t,r⟩ := (rawCases p k g.2).resolve_left (v ▸ b)
    have j0 : val g = 0 := by unfold val;bv_decide
    exact n (keepAll m s t (laneOf (by decide : 7 ∈ positions) (by rw [j0];simp)) p.ok.1 p.fr)
  refine ⟨d,block j,(j,g),arrival.mpr ⟨m,u,rfl,z⟩,?_⟩
  rcases a with rfl|rfl
  · exact .inl e
  exact .inr e

theorem present (p : Valid F) (h : Foreign F x) : x ∈ stage F := by
  obtain ⟨d,r,a,u,b⟩ := h
  have s := (List.mem_filter.mp (arrival.mp u).2.1).1
  have y (z) (e : rawIn F a.1 z = x) : x ∈ stage F := by
    obtain ⟨m,w⟩ := (rawCases p s z).resolve_left (fun h => d (e.symm.trans h))
    exact (w.symm.trans e) ▸ m
  exact b.elim (y _) (y _)

def dot15 (u : Nib) : Bool :=
  let a := (15 : Nib) &&& u
  a.getLsbD 0 ^^ a.getLsbD 1 ^^ a.getLsbD 2 ^^ a.getLsbD 3

theorem duoOf (p : Valid F) (a : Foreign F X) (b : Foreign F Y)
    (x : localTo 7 X) (s : w ∈ positions) (n : w ≠ 7) (y : localTo w Y)
    (evn : ¬dot15 (nib 7 X)) (k : ∀ z, Foreign F z → z=X ∨ z=Y) : Duo F X Y w := by
  have nz : nib 7 X ≠ 0 := by
    intro h
    have e := extract 7 (by decide) X 0 (h.trans (nib0 _).symm)
    apply a.1;unfold localTo at x;bv_decide
  have v := (show ∀ u : Nib, u ≠ 0 → ¬dot15 u → ev u by native_decide) _ nz evn
  exact ⟨p,present p a,present p b,a.1,b.1,x,y,s,n,v,fun _ m t _ r o => k _ (fromOmit p m t r o)⟩

end
end MC.Cut.Strip.RankEdit.Pair
