import FoldSplit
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
variable {w : Nat} {X Y : Mask}
open Classical

structure Band (F : List Gate) (r t : Nat) (X : Mask) : Prop where
  pos : t ∈ positions
  lane : localTo t X
  st : X ∈ stage F
  ne : X ≠ 0
  count : (arrivals F r).length = 2
  imports : ∀ a ∈ arrivals F r, signal F a = X

theorem Band.arm (b : Band F r t X) (p : Valid F) (m : (i,g) ∈ arrivals F r) :
    (g.1 = X ∧ rawIn F i g.2 = 0) ∨ (g.2 = X ∧ rawIn F i g.1 = 0) := by
  have e := b.imports _ m
  have c := singleRaw p m (by rw [e];exact b.st)
  change Flow.incoming F i g = X at e
  unfold Flow.incoming at e
  change (rawIn F i g.1 = 0 ∧ rawIn F i g.2 = g.2) ∨
    (rawIn F i g.2 = 0 ∧ rawIn F i g.1 = g.1) at c
  bv_decide

theorem Band.cost (b : Band F r t X) (p : Valid F) (e : Edit F ρ) (l : savings F ρ ≤ 2)
    (m : g ∈ F) (u : removed F ρ g) : ∃ i, (i,g) ∈ arrivals F r := by
  have k : Ripple.InStripe F r t := fun a h => by rw [b.imports _ h];exact b.lane
  have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p b.pos k h n y)
  have h : (arrivals F r).map Prod.snd ⊆ F.filter (removed F ρ) := by
    intro g a;obtain ⟨x,o,rfl⟩ := List.mem_map.mp a
    exact List.mem_filter.mpr ⟨(arrival.mp o).1,e.saves p o⟩
  have z : g ∈ (arrivals F r).map Prod.snd := by
    apply Classical.byContradiction;intro a
    have v := subLen (List.nodup_cons.mpr ⟨a,nd⟩)
      (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m,u⟩,h⟩)
    rw [List.length_cons,List.length_map,b.count] at v
    unfold savings at l;omega
  obtain ⟨⟨i,d⟩,k,rfl⟩ := List.mem_map.mp z
  exact ⟨i,k⟩

theorem saveThree (p : Valid F) (e : Edit F ρ) (b : Band F r t X) (c : Band F s w Y)
    (n : X ≠ Y) : 3 ≤ savings F ρ := by
  apply Nat.le_of_not_gt;intro v
  have all (z : Spot) (m : z ∈ arrivals F r) : val z.2 = X ^^^ Y := by
    obtain ⟨i,h⟩ := c.cost p e (by omega) (arrival.mp m).1 (e.saves p m)
    have a := b.arm (g:=z.2) (i:=z.1) p m
    have d := c.arm p h
    unfold val;bv_decide
  have l := b.count
  obtain ⟨a,d,y⟩ : ∃ a d, arrivals F r = [a,d] := by
    match z : arrivals F r with
    | [] => simp [z] at l
    | [_] => simp [z] at l
    | [a,d] => exact ⟨a,d,rfl⟩
    | _::_::_::_ => simp [z] at l
  have m : a ∈ arrivals F r := by simp [y]
  have h : d ∈ arrivals F r := by simp [y]
  have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
  have ne : a ≠ d := by simpa [y] using nd
  have k : Ripple.InStripe F r t := fun a h => by rw [b.imports _ h];exact b.lane
  exact ne (Ripple.noDuplicate p b.pos k m h (sameGate p.fr (arrival.mp h).1
    (arrival.mp m).1 ((all _ m).trans (all _ h).symm)))

theorem Band.part (b : Band F r t X) (p : Valid F) (y : i ∈ positions)
    (k : block i = r) (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    EitherZero X (Flow.rest i x) :=
  Portals.span p (r:=r) (D:=EitherZero X) ⟨.inl rfl,fun h k => xorClosed h k⟩
    (fun _ a => .inr (b.imports _ a)) _ y k _ m u n

theorem Band.visible (b : Band F r t X) (p : Valid F) (a : (i,g) ∈ arrivals F r) :
    seeAt i (val g) ≠ 0 := by
  obtain ⟨m,u,l,_⟩ := arrival.mp a
  have w := b.part p (List.mem_filter.mp u).1 l (tailVal (List.mem_map_of_mem m)) (nonstage u) (used u)
  intro z
  have k : Flow.rest i (val g) = val g := by simp [Flow.rest,z]
  rw [k] at w
  exact nonstage u ((w.resolve_left (Flow.nonzero p u)).symm ▸ b.st)

theorem Band.hide (b : Band F r t X) (p : Valid F) (a : (i,g) ∈ arrivals F r) :
    ¬Portals.view i t := by
  have u : i ∈ positions := (List.mem_filter.mp (arrival.mp a).2.1).1
  have h : seeAt i X = 0 := by rw [←b.imports _ a];exact hidden p a
  intro v;rw [viewLaw u b.pos b.lane,if_pos v] at h;exact b.ne h

end
end MC.Cut.Strip.Fold
