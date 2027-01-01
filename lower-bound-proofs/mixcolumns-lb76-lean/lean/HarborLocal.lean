import HarborBuild
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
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

theorem Build.extendAt (b : Build F P) (s : i ∈ positions)
    (u : x ∈ Bundle.stock P i) (v : y ∈ Bundle.stock P i) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ x ^^^ y ∈ Bundle.stock Q i ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 1 := by
  let Q : Bundle.Plan := ⟨P.root,fun j => if i = j then (x,y)::P.run j else P.run j⟩
  have w (j) : (P.run j).map val ⊆ (Q.run j).map val := by
    simp only [Q];split
    · exact fun _ m => List.mem_cons_of_mem _ m
    exact List.Subset.refl _
  have l : stage P.root ⊆ stage Q.root := List.Subset.refl _
  refine ⟨Q,⟨b.wf,b.fr,b.core,b.cover,?_⟩,bigger l w,?_,?_⟩
  · intro j m
    apply Bundle.monoRun _ (extSupply l w j)
    change containsAll _ (if i=j then (x,y)::P.run j else P.run j)
    split
    · subst j;exact ⟨u,v,b.ready i s⟩
    exact b.ready _ m
  · apply List.mem_append_left
    change x ^^^ y ∈ List.map val (if i=i then (x,y)::P.run i else P.run i)
    rw [if_pos rfl];exact List.mem_cons_self
  have eq (L : List Nat) (d : L.Nodup) :
      (L.map (Bundle.size Q)).sum = (L.map (Bundle.size P)).sum + if i ∈ L then 1 else 0 := by
    induction L with
    | nil => simp
    | cons j L ih =>
      obtain ⟨z,t⟩ := List.nodup_cons.mp d
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih t]
      by_cases e : i = j
      · subst j;simp [Bundle.size,Q,z];omega
      simp [Bundle.size,Q,e];omega
  rw [Bundle.totalCost,Bundle.totalCost,eq positions (by decide),if_pos s]
  change kept P.root + _ ≤ _;omega

/-- The representative is in the common stage if it serves unrelated
blocks. Within one block it suffices to be in each user's stock. -/
structure Have (F : List Gate) (P : Bundle.Plan) (x y : Mask) : Prop where
  localAt : ∀ i ∈ positions, usedAt F i x → y ∈ Bundle.stock P i
  shared : ∀ i ∈ positions, ∀ j ∈ positions, usedAt F i x → usedAt F j x →
    block i ≠ block j → y ∈ top P

theorem Have.base (l : y ∈ top P) : Have F P x y :=
  ⟨fun i _ _ => here P i l,fun _ _ _ _ _ _ _ => l⟩

theorem Have.more (h : Have F P x y) (u : Extends P Q) : Have F Q x y :=
  ⟨fun _ s v => u.store _ (h.localAt _ s v),
    fun _ s _ t v w n => u.base (h.shared _ s _ t v w n)⟩

theorem Have.sub (h : Have F P x y)
    (v : ∀ i ∈ positions, usedAt F i T → usedAt F i x) : Have F P T y :=
  ⟨fun _ s u => h.localAt _ s (v _ s u),
    fun _ s _ t a b => h.shared _ s _ t (v _ s a) (v _ t b)⟩

def Fits (F : List Gate) (x y : Mask) :=
  ∀ i ∈ positions, usedAt F i x → seeAt i y = y

theorem lowest (m : ∃ i ∈ positions, usedAt F i x)
    (k : ∀ i ∈ positions, ∀ j ∈ positions, usedAt F i x → usedAt F j x → block i = block j) :
    ∃ i ∈ positions, usedAt F i x ∧
      ∀ j ∈ positions, usedAt F j x → i = j ∨ dropHigh j ∧ i = j-1 := by
  obtain ⟨i,s,u⟩ := m
  by_cases a : dropHigh i ∧ usedAt F (i-1) x
  · obtain ⟨n,v⟩ := prevPlain a.1
    refine ⟨i-1,v,a.2,?_⟩
    intro j t w
    by_cases e : i-1 = j
    · exact .inl e
    exact .inr ((sameBlock v t e (k _ v _ t a.2 w)).resolve_right fun h => n h.1)
  refine ⟨i,s,u,?_⟩
  intro j t w
  by_cases e : i = j
  · exact .inl e
  exact .inr ((sameBlock s t e (k _ s _ t u w)).resolve_right fun h => a ⟨h.1,h.2 ▸ w⟩)

theorem Build.step (b : Build F P) {z : Mask} (l : Have F P z x) (h : Have F P z y)
    (f : Fits F z (x ^^^ y)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q z (x ^^^ y) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 1 := by
  by_cases c : ∃ i ∈ positions, ∃ j ∈ positions, usedAt F i z ∧ usedAt F j z ∧ block i ≠ block j
  · obtain ⟨i,s,j,t,u,v,e⟩ := c
    have a := Flow.overlap s t e (f _ t v)
    rw [f _ s u] at a
    obtain ⟨Q,d,w,m,n⟩ := b.extendBase (l.shared _ s _ t u v e) (h.shared _ s _ t u v e) a
    exact ⟨Q,d,w,.base m,n⟩
  have k : ∀ i ∈ positions, ∀ j ∈ positions, usedAt F i z → usedAt F j z → block i = block j :=
    fun i s j t u v => Classical.byContradiction fun e => c ⟨i,s,j,t,u,v,e⟩
  by_cases m : ∃ i ∈ positions, usedAt F i z
  · obtain ⟨i,s,u,r⟩ := lowest m k
    obtain ⟨Q,d,w,a,n⟩ := b.extendAt s (l.localAt _ s u) (h.localAt _ s u)
    refine ⟨Q,d,w,⟨?_,fun _ s _ t u v l => (l (k _ s _ t u v)).elim⟩,n⟩
    intro j t v
    rcases r _ t v with rfl|⟨o,rfl⟩
    · exact a
    have y := f _ s u
    have q : j = 1 ∨ j = 4 := by simpa [dropHigh] using o
    have e : Lens.window (j-1) &&& stripe j = 0 := by rcases q with rfl|rfl <;> decide
    exact List.mem_append_right _ (borrowStock Q o a (by unfold seeAt at y;bv_decide))
  exact ⟨P,b,stays _,⟨fun _ s u => (m ⟨_,s,u⟩).elim,
    fun _ s _ _ u _ _ => (m ⟨_,s,u⟩).elim⟩,by omega⟩

end
end MC.Cut.Strip.Harbor
