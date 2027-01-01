import RippleRepair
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
variable {σ : Ink}

/-- An edit that may break an equation only at a result sent to zero. -/
structure Strict (F : List Gate) (r : Nat) (σ : Ink) : Prop where
  ok : Valid F
  base : ∀ i, ∀ x ∈ stage F, σ i x = seeAt i x
  final : ∀ i ∈ positions, block i = r → ∀ x ∈ primary (col i), σ i x = x
  placed : ∀ i x, x ∉ stage F → σ (place F x i) x = σ i x
  rule : ∀ d, Site F r d → σ d.1 (val d.2) ≠ 0 →
      σ d.1 (val d.2) = σ d.1 d.2.1 ^^^ σ d.1 d.2.2

def ZeroAt (F : List Gate) (r : Nat) (σ : Ink) (a : Spot) :=
  Site F r a ∧ σ a.1 (val a.2) = 0

def FreeAt (F : List Gate) (r : Nat) (σ : Ink) (a : Spot) :=
  Site F r a ∧ ¬Flow.active F σ a.1 a.2

theorem ZeroAt.free (u : ZeroAt F r σ a) : FreeAt F r σ a :=
  ⟨u.1,by simp [Flow.active,tax,u.2]⟩

theorem Strict.consumer (p : Strict F r σ) (u : ZeroAt F r σ a) :
    ∃ d, Follows F r a d := by
  obtain ⟨j,s,⟨y,h,k⟩,eq⟩ := placeOf u.1.2.1
  have b : block j = r := (blockPlace F (val a.2) j).symm.trans
    ((congrArg block eq).trans u.1.2.2)
  have d := p.placed j (val a.2) (nonstage u.1.2.1)
  rw [eq,u.2] at d
  have n : val a.2 ≠ y := by
    intro l;rw [l,p.final _ s b _ h] at d
    exact Flow.nonzero p.ok u.1.2.1 (l.trans d.symm)
  obtain ⟨g,l,z,w⟩ := childPath k n
  have o : val g ∉ stage F := by
    intro v
    obtain ⟨v1,v2⟩ := (stageInfo p.ok.fr).2.2.2.1 g l v
    apply nonstage u.1.2.1
    rcases z with v|v <;> rw [v] <;> assumption
  exact ⟨(_,g),⟨l,charged s (decide_eq_true (.inl ⟨y,h,w⟩)) o,(blockPlace _ _ _).trans b⟩,z,
    (sameSource p.ok l (h:=a.2) (j:=j) z).trans eq⟩

theorem Strict.via (p : Strict F r σ) (m : ZeroAt F r σ a) (k : Follows F r a d) :
    σ d.1 (val a.2) = 0 := by
  have y := p.placed d.1 (val a.2) (nonstage m.1.2.1)
  rw [k.2.2] at y;exact y.symm.trans m.2

theorem Strict.child (p : Strict F r σ) (m : ZeroAt F r σ a) (k : Follows F r a d) :
    FreeAt F r σ d := by
  have u := p.via m k
  refine ⟨k.1,?_⟩
  rcases k.2.1 with o|o <;> rw [o] at u <;> simp [Flow.active,tax,u]

theorem Strict.raw (p : Strict F r σ) (s : i ∈ positions) (n : rawIn F i x ≠ 0) :
    σ i x = 0 := by
  obtain ⟨w,y⟩ := (rawCases p.ok s x).resolve_left n
  rw [p.base _ _ w];rw [rawIn,if_pos w,Flow.rest] at y;bv_decide

theorem Strict.imported (p : Strict F r σ) (e : a ∈ arrivals F r) : FreeAt F r σ a := by
  obtain ⟨m,u,k,n⟩ := arrival.mp e
  have s := (List.mem_filter.mp u).1
  refine ⟨⟨m,u,k⟩,?_⟩
  by_cases t : rawIn F a.1 a.2.1 = 0
  · have v : rawIn F a.1 a.2.2 ≠ 0 := by simpa [Flow.incoming,t] using n
    simp [Flow.active,tax,p.raw s v]
  simp [Flow.active,tax,p.raw s t]

theorem Strict.pass (p : Strict F r σ) (u : ZeroAt F r σ a) (k : Follows F r a d)
    (m : d ∈ arrivals F r) : ZeroAt F r σ d := by
  have l := p.via u k
  have y : rawIn F d.1 (val a.2) = 0 := if_neg (nonstage u.1.2.1)
  have s := (List.mem_filter.mp k.1.2.1).1
  have z := (arrival.mp m).2.2.2;unfold Flow.incoming at z
  refine ⟨k.1,?_⟩;apply Classical.byContradiction;intro n;apply n
  rw [p.rule d k.1 n]
  rcases k.2.1 with e|e
  · rw [←e,y] at z;rw [←e,l,p.raw s (x:=d.2.2) (by simpa using z)];simp
  rw [←e,y] at z;rw [←e,l,p.raw s (x:=d.2.1) (by simpa using z)];simp

theorem Strict.meet (p : Strict F r σ) (u : ZeroAt F r σ a) (v : ZeroAt F r σ d)
    (n : a ≠ d) (h : Follows F r a z) (k : Follows F r d z) :
    ZeroAt F r σ z ∧ z ∉ arrivals F r := by
  have d1 := p.via u h;have d2 := p.via v k
  have x : rawIn F z.1 (val a.2) = 0 := if_neg (nonstage u.1.2.1)
  have y : rawIn F z.1 (val d.2) = 0 := if_neg (nonstage v.1.2.1)
  have diff : val a.2 ≠ val d.2 := by
    intro e;apply n;apply Prod.ext _ (sameGate p.ok.fr v.1.1 u.1.1 e)
    exact h.2.2.symm.trans ((congrArg (fun t => place F t z.1) e).trans k.2.2)
  have c : (val a.2 = z.2.1 ∧ val d.2 = z.2.2) ∨ (val a.2 = z.2.2 ∧ val d.2 = z.2.1) := by
    rcases h.2.1 with b|b <;> rcases k.2.1 with w|w <;> bv_decide
  refine ⟨⟨h.1,?_⟩,fun m => (arrival.mp m).2.2.2 ?_⟩
  · apply Classical.byContradiction;intro n;apply n;rw [p.rule z h.1 n]
    rcases c with ⟨l,r⟩|⟨l,r⟩ <;> rw [←l,←r,d1,d2] <;> simp
  unfold Flow.incoming
  rcases c with ⟨l,r⟩|⟨l,r⟩ <;> rw [←l,←r,x,y] <;> simp

end
end MC.Cut.Strip.Ripple
