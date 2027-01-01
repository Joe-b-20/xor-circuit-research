import FoldRepeat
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
variable {o : Spot} {X Y : Mask}
open Classical

theorem planeSmall (p : Valid F) (f : affected F = [r]) (h : r = 0 ∨ r = 3)
    (m : a ∈ arrivals F r) (v : d ∈ arrivals F r) (x : signal F a ∈ stage F)
    (y : signal F d ∈ stage F) (n : ¬singleLane (signal F a ^^^ signal F d))
    (s : ∀ k ∈ arrivals F r, plane (signal F a) (signal F d) (signal F k))
    (l : F.length ≤ 77) :
    (F.filter (zeroGate F (signal F a) (signal F d))).length ≤ 3 := by
  have u : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have w : signal F d ≠ 0 := (arrival.mp v).2.2.2
  obtain ⟨t,z,t1⟩ := laneStage p x u
  obtain ⟨i,c,i1⟩ := laneStage p y w
  have ne : t ≠ i := by
    intro e;subst i;apply n;apply laneOf z;unfold localTo at t1 i1;bv_decide
  have b := doublePrice p z c t1 i1 x y u w ne (by
    intro j k y
    have a := affectedOf p y;rw [f,List.mem_singleton] at a
    subst j;exact s _ y)
  simp only [tariff,if_neg (pairedHidden p h m z t1),if_neg (pairedHidden p h v c i1)] at b
  omega

theorem directZero (p : Valid F) (m : a ∈ arrivals F r) (y : signal F a ∈ stage F)
    (l : plane X Y (signal F a)) : a.2 ∈ F.filter (zeroGate F X Y) := by
  refine List.mem_filter.mpr ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,?_⟩⟩
  rcases singleRaw p m y with ⟨u,v⟩|⟨u,v⟩
  · exact .inr (.inl (by simpa [Portals.signal,Flow.incoming,u,v] using l))
  exact .inl (by simpa [Portals.signal,Flow.incoming,u,v] using l)

theorem noTriangle (p : Valid F) (f : affected F = [r]) (l : F.length ≤ 77) :
    ¬Ripple.Triangle F r := by
  rintro ⟨⟨a,d,o,tri,n,x,y,q,ns⟩,price⟩
  have m := (tri a).mpr (.inl rfl)
  have v := (tri d).mpr (.inr (.inl rfl))
  have w := (tri o).mpr (.inr (.inr rfl))
  have h := Ripple.pairedOnly p f l
  obtain ⟨ρ,e⟩ := editExists p
  have A := price _ e
  have ad : a.2 ≠ d.2 := by
    intro eq
    have := repeatSmall p f h m v w n x y q eq (fun k => (tri k).mp) e;omega
  have ao : a.2 ≠ o.2 := by
    intro eq
    have b := repeatSmall p f h m w v n y x (by bv_decide) eq
      (fun k u => ((tri k).mp u).imp_right Or.symm) e
    omega
  have nz : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have ne := Harbor.distinct p v w x y (by bv_decide)
  have cap := planeSmall p f h v w x y (by rwa [←q]) (by
    intro k u;rcases (tri _).mp u with rfl|rfl|rfl <;> simp [plane,q]) l
  let S := F.filter (zeroGate F (signal F d) (signal F o))
  have z : plane (signal F d) (signal F o) (val a.2) :=
    .inr (.inr (.inr (((importedValue p m n).1).symm.trans q)))
  have a0 : a.2 ∈ S := List.mem_filter.mpr ⟨(arrival.mp m).1,decide_eq_true
    ⟨nonstage (arrival.mp m).2.1,.inr (.inr z)⟩⟩
  have d0 : d.2 ∈ S := directZero p v x (.inr (.inl rfl))
  have o0 : o.2 ∈ S := directZero p w y (.inr (.inr (.inl rfl)))
  obtain ⟨j,b⟩ := (Ripple.ordinaryStrict p r).consumer (Ripple.mixedRoot p m n).1
  have ja : j.2 ≠ a.2 := fun eq => irreflexive p (arrival.mp m).1 (eq ▸ b.2.1)
  have jd : j.2 ≠ d.2 := by
    intro k;have c := b.2.1;rw [k] at c
    exact Ripple.noStep p m n v x (by rw [show signal F a ^^^ signal F d = signal F o by bv_decide];exact y) c
  have jo : j.2 ≠ o.2 := by
    intro k;have c := b.2.1;rw [k] at c
    exact Ripple.noStep p m n w y (by rw [show signal F a ^^^ signal F o = signal F d by bv_decide];exact x) c
  have j0 : j.2 ∈ S := by
    refine List.mem_filter.mpr ⟨b.1.1,decide_eq_true ⟨nonstage b.1.2.1,?_⟩⟩
    rcases b.2.1 with t|t
    · exact .inl (t ▸ z)
    exact .inr (.inl (t ▸ z))
  have b1 := subLen (show [j.2,a.2,d.2,o.2].Nodup by simp [ja,jd,jo,ad,ao,ne])
    (show [j.2,a.2,d.2,o.2] ⊆ S by simp [j0,a0,d0,o0])
  change 4 ≤ S.length at b1;change S.length ≤ 3 at cap;omega

end
end MC.Cut.Strip.Fold
