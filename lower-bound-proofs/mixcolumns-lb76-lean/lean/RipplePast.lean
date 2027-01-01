import RippleCore
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}

def At (F : List Gate) (r i : Nat) (x : Mask) :=
  i ∈ positions ∧ block i = r ∧ usedAt F i x

theorem locate (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (u : At F r i (val g)) :
    Site F r (place F (val g) i,g) ∧ At F r (place F (val g) i) g.1 ∧
      At F r (place F (val g) i) g.2 := by
  have y := charged u.1 u.2.2 n
  have e := (blockPlace F (val g) i).trans u.2.1
  have w := (List.mem_filter.mp y).1
  obtain ⟨l,h⟩ := p.closed _ m _ w (used y)
  exact ⟨⟨m,y,e⟩,⟨w,e,l⟩,⟨w,e,h⟩⟩

/-- No propagation before the source or into an earlier group. -/
theorem prior (p : Valid F) (φ : Flag)
    (base : ∀ j, ∀ x ∈ stage F, φ j x = false)
    (move : ∀ j x, φ (place F x j) x = φ j x)
    (law : ∀ d, Site F r d → d ≠ a → φ d.1 (val d.2) = (φ d.1 d.2.1 ^^ φ d.1 d.2.2))
    (l : Sealed I F) (d : val a.2 ∉ I ∨ i < a.1)
    (m : x ∈ wires F) (v : x ∈ I) (y : At F r i x) : φ i x = false := by
  let P := fun x => x ∈ I → ∀ j, At F r j x → val a.2 ∉ I ∨ j < a.1 → φ j x = false
  suffices P x from this v i y d
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun z b _ _ _ _ _ => base _ _ ((stageInfo p.fr).1 b)
  intro h z b c t j u d
  by_cases n : val h ∈ stage F
  · exact base _ _ n
  obtain ⟨k,b1,c1⟩ := locate p z n u
  obtain ⟨b2,c2⟩ := l _ z t
  have e : val a.2 ∉ I ∨ place F (val h) j < a.1 :=
    d.imp_right (Nat.lt_of_le_of_lt (placeLe _ _ _))
  have q : (place F (val h) j,h) ≠ a := by
    rintro rfl;exact e.elim (fun y => y t) (fun y => (Nat.lt_irrefl _) y)
  rw [←move j]
  exact (law _ k q).trans (by simp only [b b2 _ b1 e,c c2 _ c1 e];rfl)

theorem Wave.parentZero (p : Wave F r a φ) :
    φ a.1 a.2.1 = false ∧ φ a.1 a.2.2 = false := by
  obtain ⟨I,l,b,c,y⟩ := Flow.before p.ok p.site.1
  have s := (List.mem_filter.mp p.site.2.1).1
  obtain ⟨u,v⟩ := p.ok.closed _ p.site.1 _ s (used p.site.2.1)
  obtain ⟨m,n⟩ := Flow.parents p.ok p.site.1
  exact ⟨prior p.ok _ p.zero p.move p.step l (.inl y) m b ⟨s,p.site.2.2,u⟩,
    prior p.ok _ p.zero p.move p.step l (.inl y) n c ⟨s,p.site.2.2,v⟩⟩

theorem Wave.order (p : Wave F r a φ) (m : x ∈ wires F)
    (u : At F r i x) (v : φ i x) : a.1 ≤ i := by
  have l : Sealed (wires F) F := fun _ h _ => Flow.parents p.ok h
  apply Nat.le_of_not_gt;intro t
  have w := prior p.ok _ p.zero p.move p.step l (.inr t) m m u
  rw [v] at w;contradiction

theorem Wave.triangular (p : Wave F r a φ) (q : Wave F r d ψ) (n : a ≠ d) :
    φ d.1 (val d.2) = false ∨ ψ a.1 (val a.2) = false := by
  apply Classical.byContradiction;intro w
  let P := fun x => ∀ i, At F r i x → φ i x = false ∧ ψ i x = false
  suffices P (val a.2) from w (.inr (this _ ⟨(List.mem_filter.mp p.site.2.1).1,p.site.2.2,
    used p.site.2.1⟩).2)
  have k (x) (m : x ∈ stage F) : P x := fun i _ => ⟨p.zero i _ m,q.zero i _ m⟩
  apply ancestors (P:=P) p.ok.ok.1 _ _ (tailVal (List.mem_map_of_mem p.site.1))
  · exact fun _ m _ => k _ ((stageInfo p.ok.fr).1 m)
  intro h m b c i t
  by_cases z : val h ∈ stage F
  · exact k _ z i t
  obtain ⟨l,b1,c1⟩ := locate p.ok m z t
  let u : Spot := (place F (val h) i,h)
  have x1 (e : u ≠ a) : φ u.1 (val u.2) = false :=
    (p.step _ l e).trans (by simp only [(b _ b1).1,(c _ c1).1];rfl)
  have x2 (e : u ≠ d) : ψ u.1 (val u.2) = false :=
    (q.step _ l e).trans (by simp only [(b _ b1).2,(c _ c1).2];rfl)
  by_cases e : u = a
  · exact (w (.inr (e ▸ x2 (e ▸ n)))).elim
  by_cases f : u = d
  · exact (w (.inl (f ▸ x1 e))).elim
  rw [←p.move i,←q.move i]
  exact ⟨x1 e,x2 f⟩

end
end MC.Cut.Strip.Ripple
