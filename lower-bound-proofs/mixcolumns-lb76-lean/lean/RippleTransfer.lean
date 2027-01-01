import RippleFork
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

def key (a : Spot) := seeAt a.1 (val a.2)
def amp (a d : Spot) (ψ : Flag) := key a ^^^ (if ψ a.1 (val a.2) then key d else 0)
def dye (a d : Spot) (φ ψ : Flag) (i : Nat) (x : Mask) :=
  if φ i x then amp a d ψ else 0
def mix (a d : Spot) (φ ψ : Flag) (i : Nat) (x : Mask) :=
  seeAt i x ^^^ dye a d φ ψ i x ^^^ dye d a ψ φ i x

theorem simultaneous (p : Wave F r a φ) (q : Wave F r d ψ) (n : a ≠ d) :
    mix a d φ ψ a.1 (val a.2) = 0 ∧ mix a d φ ψ d.1 (val d.2) = 0 := by
  have z := p.triangular q n
  simp only [mix,dye,amp,Ripple.key,p.start,q.start,↓reduceIte]
  bv_decide

theorem base (p : Wave F r a φ) (q : Wave F r d ψ) (m : x ∈ stage F) :
    mix a d φ ψ i x = seeAt i x := by simp [mix,dye,p.zero i _ m,q.zero i _ m]

theorem keySafe (m : Site F r a) (e : block i = r) (s : dropHigh i)
    (u : a.1 ≤ i-1) : key a &&& stripe i = 0 := by
  have v : i = 1 ∨ i = 4 := by simpa [dropHigh] using s
  have o : a.1 = i-1 := by
    have h : i ∈ positions := by rcases v with rfl|rfl <;> decide
    rcases sameBlock (List.mem_filter.mp m.2.1).1 h (by omega)
        (m.2.2.trans e.symm) with ⟨_,y⟩|⟨_,y⟩ <;> omega
  have h : Lens.window a.1 &&& stripe i = 0 := by rw [o];rcases v with rfl|rfl <;> decide
  unfold Ripple.key seeAt;bv_decide

theorem dyeSafe (p : Wave F r a φ) (q : Wave F r d ψ) (e : block i = r) (s : dropHigh i)
    (m : x ∈ wires F) (y : usedAt F (i-1) x) :
    dye a d φ ψ (i-1) x &&& stripe i = 0 := by
  unfold dye;split
  next w =>
    have z := p.order m ⟨(prevPlain s).2,(blockEq s).trans e,y⟩ w
    have k := keySafe p.site e s z
    unfold amp;split
    next l =>
      have h := q.order (tailVal (List.mem_map_of_mem p.site.1))
        ⟨(List.mem_filter.mp p.site.2.1).1,p.site.2.2,used p.site.2.1⟩ l
      have := keySafe q.site e s (Nat.le_trans h z)
      bv_decide
    simpa using k
  simp

theorem mixLegal (p : Wave F r a φ) (q : Wave F r d ψ) (n : a ≠ d) :
    Legal F (atBlock r) (mix a d φ ψ) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i s _ x m;rw [base p q m];exact List.mem_cons.mpr (baseMem p.ok s m)
  · intro i s e z m;simp [mix,dye,p.out _ s e _ m,q.out _ s e _ m,dest s m]
  · intro i s e k x v t l
    have z := (ordinary p.ok whole).handoff _ s trivial k _ v t l
    have b := p.move i x;have c := q.move i x
    rw [place,if_pos ⟨k,v⟩] at b c
    have y : i=1 ∨ i=4 := by simpa [dropHigh] using k
    have u : usedAt F (i-1) x := by
      rcases y with rfl|rfl
      · exact borrowed (i:=0) (.inl rfl) v t
      exact borrowed (i:=3) (.inr rfl) v t
    obtain ⟨g,m,h,_⟩ := ((boxInfo _ _ _).2.2 x v).resolve_left l
    have w : x ∈ wires F := h ▸ tailVal (List.mem_map_of_mem m)
    have s1 := dyeSafe p q e k w u;have s2 := dyeSafe q p e k w u
    have eq : mix a d φ ψ i x = mix a d φ ψ (i-1) x := by simp only [mix,dye,b,c,z.1]
    refine ⟨eq,?_⟩
    rw [eq,mix];bv_decide
  intro g m i u e y _ _
  have k : Site F r (i,g) := ⟨m,u,e⟩
  obtain ⟨l,h⟩ := simultaneous p q n
  have k1 : (i,g) ≠ a := by rintro rfl;exact y l
  have k2 : (i,g) ≠ d := by rintro rfl;exact y h
  have t : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
  have b : φ i (val g) = (φ i g.1 ^^ φ i g.2) := p.step _ k k1
  have c : ψ i (val g) = (ψ i g.1 ^^ ψ i g.2) := q.step _ k k2
  simp only [mix,dye,t,b,c];bv_decide

end
end MC.Cut.Strip.Ripple
