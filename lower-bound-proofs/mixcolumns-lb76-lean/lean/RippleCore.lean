import HarborFront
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

abbrev Flag := Nat → Mask → Bool
def point (F : List Gate) (i : Nat) (x : Mask) := (place F x i,x)
def unit (a : Spot) := (a.1,val a.2)
def Site (F : List Gate) (r : Nat) (a : Spot) :=
  a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ block a.1 = r
def Follows (F : List Gate) (r : Nat) (a d : Spot) :=
  Site F r d ∧ Child a.2 d.2 ∧ place F (val a.2) d.1 = a.1

theorem placeId (h : i ∈ usesAt F g) : place F (val g) i = i := by
  have a : val g ∉ box (stage F) i F := by
    have k := (List.mem_filter.mp h).2;simp [privateAt] at k;exact k.2
  simp [place,a]

theorem pointEq (h : i ∈ usesAt F g) : point F i (val g) = unit (i,g) :=
  Prod.ext (placeId h) rfl

theorem unitInj (p : Valid F) (m : a.2 ∈ F) (n : d.2 ∈ F)
    (e : unit a = unit d) : a = d :=
  Prod.ext (congrArg (fun x : Nat × Mask => x.1) e) (sameGate p.fr n m (congrArg Prod.snd e))

theorem link (m : Site F r d) :
    Follows F r a d ↔ point F d.1 d.2.1 = unit a ∨ point F d.1 d.2.2 = unit a := by
  simp only [point,unit,Prod.mk.injEq]
  constructor
  · rintro ⟨_,v|v,y⟩
    · exact .inl ⟨by rw [←v];exact y,v.symm⟩
    exact .inr ⟨by rw [←v];exact y,v.symm⟩
  rintro (⟨x,y⟩|⟨x,y⟩)
  · exact ⟨m,.inl y.symm,by rwa [←y]⟩
  exact ⟨m,.inr y.symm,by rwa [←y]⟩

structure Wave (F : List Gate) (r : Nat) (a : Spot) (φ : Flag) : Prop where
  ok : Valid F
  site : Site F r a
  zero : ∀ i, ∀ x ∈ stage F, φ i x = false
  out : ∀ i ∈ positions, block i = r → ∀ x ∈ primary (col i), φ i x = false
  move : ∀ i x, φ (place F x i) x = φ i x
  step : ∀ d, Site F r d → d ≠ a →
    φ d.1 (val d.2) = (φ d.1 d.2.1 ^^ φ d.1 d.2.2)
  start : φ a.1 (val a.2)

theorem waveOf (q : Picks F r f a.1 a.2) : Wave F r a (Portals.label F f) := by
  refine ⟨q.valid,⟨q.mem,q.use,q.loc⟩,?_,?_,fun _ _ => movedLabel _ _ _ _,?_,q.start⟩
  · intro i x m;simp only [Portals.label,Portals.residue,if_pos m,q.lin.zero]
  · intro i s _ x m
    have e := dest s m
    have h : Portals.residue F i x = 0 := by rw [Portals.residue];split <;> simp [Flow.rest,e]
    rw [Portals.label,h,q.lin.zero]
  intro d v l
  have no : f (Flow.incoming F d.1 d.2) = false :=
    Bool.eq_false_iff.mpr fun t => l (q.only _ _ v.1 v.2.1 v.2.2 t)
  rw [Portals.rule q.lin v.2.1,no];simp

theorem initial (p : Valid F) (e : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = b')
    (n : signal F a ≠ signal F b') : ∃ φ, Wave F r a φ := by
  have m := (e a).mpr (.inl rfl)
  obtain ⟨k,y,c,z⟩ := arrival.mp m
  obtain ⟨f,l,h,d⟩ := apart (x:=signal F a) z n
  refine ⟨_,waveOf (f:=f) ⟨p,l,k,y,c,h,?_⟩⟩
  intro j g u v w t
  have b : (j,g) ∈ arrivals F r := arrival.mpr ⟨u,v,w,by
    intro a;change Flow.incoming F j g = 0 at a;rw [a,l.zero] at t;contradiction⟩
  rcases (e _).mp b with a1|a1
  · exact a1
  change f (signal F (j,g)) = true at t
  rw [a1,d] at t;contradiction

theorem Wave.consumer (p : Wave F r a φ) : ∃ d, Follows F r a d := by
  obtain ⟨j,s,⟨y,h,k⟩,eq⟩ := placeOf p.site.2.1
  have b : block j = r := (blockPlace F (val a.2) j).symm.trans
    ((congrArg block eq).trans p.site.2.2)
  have d := p.move j (val a.2)
  rw [eq,p.start] at d
  have n : val a.2 ≠ y := by intro l;rw [l,p.out _ s b _ h] at d;contradiction
  obtain ⟨g,l,z,w⟩ := childPath k n
  have o : val g ∉ stage F := by
    intro u
    obtain ⟨v1,v2⟩ := (stageInfo p.ok.fr).2.2.2.1 g l u
    apply nonstage p.site.2.1
    rcases z with v|v <;> rw [v] <;> assumption
  exact ⟨(_,g),⟨l,charged s (decide_eq_true (.inl ⟨y,h,w⟩)) o,(blockPlace _ _ _).trans b⟩,z,
    (sameSource p.ok l (h:=a.2) (j:=j) z).trans eq⟩

end
end MC.Cut.Strip.Ripple
