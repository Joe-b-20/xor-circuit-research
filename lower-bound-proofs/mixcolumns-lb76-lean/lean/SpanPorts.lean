import SpanForce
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
theorem darkIndex (p : Valid F) (q : Only F 7) (m : a ∈ arrivals F r) :
    (r = 2 ∨ r = 5 ∨ r = 6) ∧ a.1 = r := by
  have d := q.dark p (by decide) m
  obtain ⟨_,u,y,_⟩ := arrival.mp m
  rw [←y]
  exact (show ∀ i ∈ positions, ¬Portals.view i 7 →
    (block i = 2 ∨ block i = 5 ∨ block i = 6) ∧ i = block i by decide)
      _ (List.mem_filter.mp u).1 d

theorem darkBlock (p : Valid F) (q : Only F 7) (m : r ∈ affected F) :
    r = 2 ∨ r = 5 ∨ r = 6 := by
  obtain ⟨a,h⟩ := entryAt p m
  exact (darkIndex p q h).1

theorem distantSavings (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (n : ¬joint 7 r s s) :
    (arrivals F r).length + (arrivals F s).length ≤ savings F ρ := by
  have nd (r) : ((arrivals F r).map Prod.snd).Nodup :=
    injMapND ((slotsDistinct p).filter _) (fun _ m _ u h =>
      Ripple.noDuplicate p (by decide : 7 ∈ positions) (q.signals r) m u h)
  rw [←List.length_append]
  apply e.paidOnce p
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
    intro g m h w eq
    obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,v,rfl⟩ := List.mem_map.mp w
    have b := (darkIndex p q u).2
    have c := (darkIndex p q v).2
    have l : a.1 ∈ usesAt F a.2 := (arrival.mp u).2.1
    have t : d.1 ∈ usesAt F d.2 := (arrival.mp v).2.1
    rw [←eq] at t
    have y : val a.2 ∈ wires F := tailVal (List.mem_map_of_mem (arrival.mp u).1)
    apply n;rw [←b,←c]
    exact intersection p (by decide : 7 ∈ positions) q.signals
      (List.mem_filter.mp l).1 (List.mem_filter.mp t).1 (List.mem_filter.mp t).1
      y (nonstage l) (Trail.used l) (Trail.used t) (Trail.used t)
  intro a m
  rcases List.mem_append.mp m with h|h <;> exact ⟨_,h⟩

structure Port (F : List Gate) (r : Nat) (W : Mask → Prop) : Prop where
  space : Space W
  supplies : ∀ x, W x → x ∈ (0:Mask)::stage F
  atEntry : ∀ a ∈ arrivals F r, W (signal F a)

theorem uniformPort (m : Uniform F r t T) : Port F r (EitherZero T) := by
  refine ⟨⟨.inl rfl,fun h v => xorClosed h v⟩,?_,fun _ u => .inr (m.imports _ u)⟩
  intro x d;rcases d with h|h <;> rw [h]
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ m.st

theorem triPort (c : Bridge.Triangle F r) :
    (arrivals F r).length = 3 ∧ ∃ W, Port F r W := by
  obtain ⟨u,_,_,a,b,c,m,y⟩ := c
  have e : signal F c = signal F a ^^^ signal F b := by bv_decide
  have l := u a (by simp [m])
  have v := u b (by simp [m])
  have d := u c (by simp [m])
  refine ⟨by simp [m],plane (signal F a) (signal F b),planeSpace _ _,?_,?_⟩
  · intro x h;rcases h with h|h|h|h <;> rw [h]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ l
    · exact List.mem_cons_of_mem _ v
    exact List.mem_cons_of_mem _ (e ▸ d)
  intro x n
  simp only [m,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  exact .inr (.inr (.inr e))

theorem projectedError (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (s : j ∈ positions) (c : Space W)
    (k : ∀ i g, Impact F 7 j i g → W (signal F (i,g))) :
    ∀ x ∈ primary (col j), W (Harbor.diff ρ x) := by
  intro x m;apply e.outputSpan p s c _ m
  intro g m n u
  have side (x) (a : x = g.1 ∨ x = g.2) : W (seeAt j (lost F g x)) := by
    unfold Harbor.lost
    split
    next h =>
      obtain ⟨i,d,l⟩ := bySignal p q m n a h
      rw [←l,viewLaw s (by decide : 7 ∈ positions) (q.signals _ _ d)]
      split
      next v => exact k _ _ ⟨d,u,v⟩
      exact c.zero
    rw [show seeAt j 0 = 0 by simp [seeAt]];exact c.zero
  rw [show seeAt j (Harbor.leak F g) =
      seeAt j (lost F g g.1) ^^^ seeAt j (lost F g g.2) by unfold Harbor.leak seeAt;bv_decide]
  exact c.add (side _ (.inl rfl)) (side _ (.inr rfl))

theorem Port.hand (p : Valid F) (q : Only F 7) (e : Edit F ρ) (s : j ∈ positions)
    (w : Port F r W) (c : ∀ i g, Impact F 7 j i g → block i = r) : OnHand F ρ j := by
  intro x m
  exact w.supplies _ (projectedError p q e s w.space (fun i g u =>
    w.atEntry _ (by rw [←c i g u];exact u.1)) x m)
end SpanX

end
end MC.Cut.Strip.Fold
