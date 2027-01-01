import PortalsDual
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
variable {s t₁ t₂ : Nat}
variable {l : Nat}

def shade (r s t i : Nat) (x : Mask) : Mask :=
  if dark r s t i then seeAt i x else 0

theorem Profile.shadeTax (q : Profile F r s t D) (o : dark r s t i) :
    tax F H (shade r s t) i g = tax F H seeAt i g := by
  by_cases y : dropHigh i
  · have d := darkDown q.fault.left q.fault.right y o
    simp [tax,pass,shade,o,d]
  simp [tax,pass,shade,o,y]

theorem Profile.shadePaid (q : Profile F r s t D) (o : dark r s t i)
    (p : Flow.paid F seeAt i g) : Flow.paid F (shade r s t) i g :=
  ⟨p.1,p.2.1,by rw [Flow.active,q.shadeTax o];exact p.2.2⟩

theorem sameIssued (F : List Gate) (s : i ∈ positions) (x : Mask)
    (m : x ∈ (runInk F F seeAt i F).map val) : ∃ g, Flow.paid F seeAt i g ∧ seeAt i (val g) = x := by
  obtain ⟨q,b,e⟩ := List.mem_map.mp m
  obtain ⟨g,y,rfl⟩ := List.mem_map.mp b
  obtain ⟨a,c⟩ := List.mem_filter.mp y
  obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp c
  exact ⟨g,⟨a,List.mem_filter.mpr ⟨s,d⟩,z⟩,(Lens.linear _ _).symm.trans e⟩

theorem Profile.darkIssued (y : Profile F r t₁ t₂ D) (o : dark r t₁ t₂ i) (s : i ∈ positions) (m : x ∈ wires F) (u : usedAt F i x)
    (n : seeAt i x ≠ 0) (b : seeAt i x ∉ stage F) : ∃ k g, Flow.paid F (shade r t₁ t₂) k g ∧ shade r t₁ t₂ k (val g) = seeAt i x := by
  have p := y.ok
  have q := ordinary p whole
  have c := (run p q s (ready p q s) (List.Subset.refl _) p.ok.1).2 _ m u
  rcases List.mem_append.mp c with v|v
  · obtain ⟨g,w,a⟩ := sameIssued _ s _ v
    exact ⟨i,g,y.shadePaid o w,by simp [shade,o,a]⟩
  have z := (List.mem_append.mp ((List.mem_cons.mp v).resolve_left n)).resolve_left b
  rw [Bundle.carry] at z;split at z
  next d =>
    have y0 : i=1 ∨ i=4 := by simpa [dropHigh] using d
    have r : i-1 ∈ positions := by rcases y0 with rfl|rfl <;> decide
    have a := (List.mem_append.mp (List.mem_filter.mp z).1).resolve_right b
    obtain ⟨g,w,e⟩ := sameIssued F r _ a
    have k := darkDown y.fault.left y.fault.right d o
    exact ⟨i-1,g,y.shadePaid k w,by simp [shade,k,e]⟩
  contradiction

theorem Profile.cross (q : Profile F r t₁ t₂ D) (o : dark r t₁ t₂ i) (s : i ∈ positions) (t : j ∈ positions)
    (e : block i ≠ block j) (c : ¬crosses F (block j))
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) (n : seeAt i x ≠ 0) :
    Reach F (shade r t₁ t₂) (seeAt i x) := by
  have p := q.ok
  let P := fun x : Mask => x ∈ wires F → usedAt F i x → usedAt F j x → seeAt i x ≠ 0 →
    Reach F (shade r t₁ t₂) (seeAt i x)
  suffices P x from this m u v n
  apply ancestors (P:=P) p.ok.1 _ _ m
  · intro x a _ _ _ _ n
    exact .base ((baseMem p s ((stageInfo p.fr).1 a)).resolve_left n)
  intro g mg l r w y z d
  by_cases b : seeAt i (val g) ∈ stage F
  · exact .base b
  have out : val g ∉ stage F := fun u => b ((baseMem p s u).resolve_left d)
  have a := overlap s t e (withinBlock p t c w out z)
  obtain ⟨l1,r1⟩ := p.closed g mg _ s y
  obtain ⟨l2,r2⟩ := p.closed g mg _ t z
  obtain ⟨ml,mr⟩ := parents p mg
  have q0 : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (Lens.linear i g).symm
  by_cases d1 : seeAt i g.1 = 0
  · rw [q0,d1] at d ⊢
    simpa using r mr r1 r2 (by simpa using d)
  by_cases d2 : seeAt i g.2 = 0
  · rw [q0,d2] at d ⊢
    simpa using l ml l1 l2 (by simpa using d)
  obtain ⟨k,h,hp,he⟩ := q.darkIssued o s w y d b
  rw [←Lens.linear i g] at a ⊢
  exact .more (k:=pairAt i g) a (l ml l1 l2 d1) (r mr r1 r2 d2) hp
    (he.trans (Lens.linear i g).symm)


end
end MC.Cut.Strip.Portals
