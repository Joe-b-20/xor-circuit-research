import RippleLine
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

theorem Strict.rootUnique (p : Strict F r σ) (l : TightAt F r σ)
    (u : Root F r σ a) (v : Root F r σ d) : a = d := by
  apply Classical.byContradiction;intro n
  obtain ⟨z,m,w⟩ := p.full l u (.inl v.1) n
  obtain ⟨t,k⟩ := p.consumer m
  exact v.2 _ m (w _ k ▸ k)

theorem Strict.noFork (p : Strict F r σ) (l : TightAt F r σ) (m : ZeroAt F r σ a) :
    ¬Forks F r a := by
  rintro ⟨u,v,h,k,n⟩
  obtain ⟨d,w⟩ := p.root m
  have b : d ≠ u := by rintro rfl;exact w.2 _ m h
  obtain ⟨z,y,c⟩ := p.full l w (.inr ⟨a,m,h⟩) b
  obtain ⟨t,x⟩ := p.consumer y
  have eq : z = a := p.unique l y m (c _ x ▸ x) h
  subst z
  exact n (c _ k).symm

theorem ordinaryStrict (p : Valid F) (r) : Strict F r seeAt :=
  ⟨p,fun _ _ _ => rfl,fun _ s _ _ m => dest s m,fun _ _ n => placedView _ n _,
    fun _ _ _ => (Lens.linear _ _).symm⟩

theorem mixedRoot (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F) :
    Root F r seeAt a := by
  obtain ⟨l,u,b,_⟩ := arrival.mp m
  refine ⟨⟨⟨l,u,b⟩,(importedValue p m n).2.2.2.1⟩,?_⟩
  intro d h y
  have k := basicOf p m n
  apply nonstage h.1.2.1
  rcases y.2.1 with z|z
  · rw [z];exact k.1
  rw [z];exact k.2

def pivot (a : Spot) (φ : Flag) (i : Nat) (x : Mask) :=
  seeAt i x ^^^ (if φ i x then key a else 0)

theorem Wave.pin (p : Wave F r a φ) : ZeroAt F r (pivot a φ) a :=
  ⟨p.site,by simp [pivot,p.start,Ripple.key]⟩

theorem Wave.strict (p : Wave F r a φ) : Strict F r (pivot a φ) := by
  refine ⟨p.ok,fun i x m => by simp [pivot,p.zero i _ m],
    fun i s e x m => by simp [pivot,p.out _ s e _ m,dest s m],
    fun i x n => by simp only [pivot,placedView x n i,p.move],?_⟩
  intro d k n
  have e : d ≠ a := by rintro rfl;exact n p.pin.2
  have l : seeAt d.1 (val d.2) = seeAt d.1 d.2.1 ^^^ seeAt d.1 d.2.2 := (Lens.linear _ _).symm
  simp only [pivot,p.step d k e,l];bv_decide

theorem Wave.legal (p : Wave F r a φ) : Legal F (atBlock r) (pivot a φ) := by
  refine ⟨?_,fun _ s e _ m => p.strict.final _ s e _ m,?_,?_⟩
  · intro i s _ x m;rw [p.strict.base i _ m];exact List.mem_cons.mpr (baseMem p.ok s m)
  · intro i s e k x v t l
    have z := (ordinary p.ok whole).handoff _ s trivial k _ v t l
    have b := p.strict.placed i x l;rw [place,if_pos ⟨k,v⟩] at b
    have y : i=1 ∨ i=4 := by simpa [dropHigh] using k
    have u : usedAt F (i-1) x := by
      rcases y with rfl|rfl
      · exact borrowed (i:=0) (.inl rfl) v t
      exact borrowed (i:=3) (.inr rfl) v t
    obtain ⟨g,m,h,_⟩ := ((boxInfo _ _ _).2.2 x v).resolve_left l
    have w : x ∈ wires F := h ▸ tailVal (List.mem_map_of_mem m)
    refine ⟨b.symm,?_⟩;rw [←b,pivot];split
    next c =>
      have k1 := p.order w ⟨(prevPlain k).2,(blockEq k).trans e,u⟩ c
      have := keySafe p.site e k k1
      bv_decide
    bv_decide
  exact fun g m i v e n _ _ => p.strict.rule (i,g) ⟨m,v,e⟩ n

theorem fork (p : Wave F r a φ) : ∃ d ψ, Wave F r d ψ ∧ Forks F r d := by
  suffices ∀ n : Nat, ∀ {a φ}, Wave F r a φ → mass F φ = n →
      ∃ d ψ, Wave F r d ψ ∧ Forks F r d from this _ p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a φ p e
    by_cases h : Forks F r a
    · exact ⟨_,_,p,h⟩
    obtain ⟨d,v⟩ := p.consumer
    have u (k) (w : Follows F r a k) : k = d := Classical.byContradiction
      fun n => h ⟨k,d,w,v,n⟩
    exact ih _ (e ▸ p.shrinks) (p.advance v u) rfl

theorem twoExtra (h : Isolates F r) : Earns F r ((arrivals F r).length + 2) := by
  obtain ⟨f,i,g,q⟩ := h
  obtain ⟨d,ψ,p,w⟩ := fork (waveOf (a:=(i,g)) q)
  refine ⟨_,p.legal,Nat.le_of_not_gt ?_⟩
  intro l
  exact p.strict.noFork (by unfold TightAt;omega) p.pin w

end
end MC.Cut.Strip.Ripple
