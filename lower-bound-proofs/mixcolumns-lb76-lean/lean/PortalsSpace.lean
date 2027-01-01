import PortalsVisible
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}

structure Space (D : Mask → Prop) : Prop where
  zero : D 0
  add : ∀ {x y}, D x → D y → D (x ^^^ y)

def Residues (F : List Gate) (r : Nat) (D : Mask → Prop) :=
  ∀ i ∈ positions, block i = r → ∀ x ∈ wires F, usedAt F i x → x ∉ stage F → D (rest i x)

/-- The incoming masks generate every outside residue, even when a donor
supplies a receiver with a smaller view of the same gate. -/
theorem span (p : Valid F) (l : Space D) (y : ∀ a ∈ arrivals F r, D (signal F a)) :
    Residues F r D := by
  intro i s e x m u n
  suffices ∀ G : List Gate, wellFormed G → G ⊆ F →
      ∀ i ∈ positions, block i = r → ∀ x ∈ wires G, usedAt F i x → D (residue F i x) by
    simpa only [residue,if_neg n] using this F p.ok.1 (List.Subset.refl _) i s e x m u
  intro G
  induction G with
  | nil =>
    intro w a i s e x m u
    rw [residue,if_pos ((stageInfo p.fr).1 m)];exact l.zero
  | cons g G ih =>
    intro w a i s e x m u
    obtain ⟨⟨a1,a2⟩,w1⟩ := wf_cons.mp w
    obtain ⟨mg,b⟩ := List.cons_subset.mp a
    rcases List.mem_cons.mp m with rfl|m
    · by_cases t : val g ∈ stage F
      · rw [residue,if_pos t];exact l.zero
      let k := place F (val g) i
      have c : k ∈ usesAt F g := charged s u t
      have d : block k = r := (blockPlace _ _ _).trans e
      have k1 := (List.mem_filter.mp c).1
      obtain ⟨r1,r2⟩ := p.closed g mg k k1 (used c)
      have v : D (Flow.incoming F k g) := by
        by_cases o : Flow.incoming F k g = 0
        · rw [o];exact l.zero
        exact y (k,g) (arrival.mpr ⟨mg,c,d,o⟩)
      have z := l.add (l.add (ih w1 b k k1 d _ a1 r1) (ih w1 b k k1 d _ a2 r2)) v
      have f : seeAt k (val g) = seeAt i (val g) := placedView _ t _
      have h : residue F i (val g) = (residue F k g.1 ^^^ residue F k g.2) ^^^
          Flow.incoming F k g := by
        rw [residue,if_neg t,Flow.rest,←f,←Flow.rest,val,restXor,Portals.split F k g.1,
          Portals.split F k g.2,Flow.incoming]
        bv_decide
      rw [h];exact z
    exact ih w1 b i s e x m u

def plane (A B x : Mask) := x = 0 ∨ x = A ∨ x = B ∨ x = A ^^^ B
theorem planeSpace (A B : Mask) : Space (plane A B) := by
  refine ⟨.inl rfl,?_⟩
  intro x y l k
  unfold plane at *;bv_decide

theorem laneStage (p : Valid F) (m : x ∈ stage F) (v : x ≠ 0) :
    ∃ i ∈ positions, localTo i x := by
  obtain ⟨j,s,n⟩ := someLane v
  exact ⟨j,s,(stageInfo p.fr).2.2.1 _ m j s n⟩

theorem stripeApart (a : i ∈ positions) (b : j ∈ positions) (e : i ≠ j) :
    stripe i &&& stripe j = 0 :=
  (show ∀ i ∈ positions, ∀ j ∈ positions, i ≠ j → stripe i &&& stripe j = 0 by native_decide)
    _ a _ b e

theorem sameLane {z : Mask} (u : i ∈ positions) (w : localTo i x) (a : x ≠ 0)
    (v : j ∈ positions) (b : localTo j y) (c : y ≠ 0) (k : t ∈ positions) (d : localTo t z)
    (e : x ^^^ y ^^^ z = 0) : i = j := by
  apply Classical.byContradiction;intro n
  have h := stripeApart u v n
  unfold localTo at w b d
  by_cases f : i = t
  · subst t;bv_decide
  have := stripeApart u k f;bv_decide

end
end MC.Cut.Strip.Portals
