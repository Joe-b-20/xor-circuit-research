import LensResult
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

abbrev Region := Nat → Prop
def whole : Region := fun _ => True
def atBlock (r : Nat) : Region := fun b => b = r
abbrev Ink := Nat → Mask → Mask
variable {f : Ink} {H : List Gate}

/-- An extra handoff is allowed when the preceding program already
produces the very same replacement and it has no receiving stripe. -/
def pass (F : List Gate) (f : Ink) (i : Nat) (x : Mask) :=
  dropHigh i && usedAt F (i-1) x && f i x == f (i-1) x && (f i x &&& stripe i) == 0

/-- The replacement of a stage value must be free. Every required
output stays fixed. A result already available needs no gate equation. -/
structure WithBase (F H : List Gate) (D : Region) (f : Ink) : Prop where
  start : ∀ i ∈ positions, D (block i) → ∀ x ∈ stage F, f i x ∈ (0:Mask)::stage H
  finish : ∀ i ∈ positions, D (block i) → ∀ x ∈ primary (col i), f i x = x
  handoff : ∀ i ∈ positions, D (block i) → dropHigh i → ∀ x ∈ box (stage F) i F,
    usedAt F i x → x ∉ stage F → f i x = f (i-1) x ∧ f i x &&& stripe i = 0
  equation : ∀ g ∈ F, ∀ i ∈ usesAt F g, D (block i) → f i (val g) ≠ 0 →
    f i (val g) ∉ stage H → ¬pass F f i (val g) → f i (val g) = f i g.1 ^^^ f i g.2

def tax (F H : List Gate) (f : Ink) (i : Nat) (g : Gate) :=
  f i (val g) != 0 && f i g.1 != 0 && f i g.2 != 0 && !(stage H).contains (f i (val g)) && !pass F f i (val g)
abbrev Legal (F : List Gate) := WithBase F F
abbrev active (F : List Gate) := tax F F
def color (f : Ink) (i : Nat) (g : Gate) : Gate := (f i g.1,f i g.2)
def runInk (F H : List Gate) (f : Ink) (i : Nat) (G : List Gate) :=
  (G.filter fun g => privateAt F i g && tax F H f i g).map (color f i)
def build (F H : List Gate) (f : Ink) : Bundle.Plan := ⟨H,fun i => runInk F H f i F⟩
def stocked (F H : List Gate) (f : Ink) (i : Nat) :=
  ∀ x ∈ wires F, (x ∈ box (stage F) i F ∨ pass F f i x) → usedAt F i x → x ∉ stage F →
    f i x ∈ Bundle.supply (build F H f) i

theorem seedInk (q : WithBase F H whole f) (s : i ∈ positions) (m : x ∈ stage F) :
    f i x ∈ Bundle.supply (build F H f) i := by
  rcases List.mem_cons.mp (q.start _ s trivial _ m) with v|v
  · rw [v];exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl v))

theorem run (p : Valid F) (q : WithBase F H whole f) (s : i ∈ positions)
    (b : stocked F H f i) (sub : G ⊆ F) (w : wellFormed G) :
    containsAll (Bundle.supply (build F H f) i) (runInk F H f i G) ∧
    ∀ x ∈ wires G, usedAt F i x → f i x ∈ (runInk F H f i G).map val ++ Bundle.supply (build F H f) i := by
  induction G with
  | nil => exact ⟨True.intro,fun _ m _ => seedInk q s ((stageInfo p.fr).1 m)⟩
  | cons g G ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp sub
    obtain ⟨⟨l,r⟩,v⟩ := wf_cons.mp w
    obtain ⟨u,k⟩ := ih t v
    have eq : runInk F H f i (g::G) = if privateAt F i g && tax F H f i g then
        color f i g :: runInk F H f i G else runInk F H f i G := by
      rw [runInk,List.filter_cons];split <;> rfl
    rw [eq];split
    next e =>
      simp only [tax,Bool.and_eq_true,bne_iff_ne] at e
      have a : val (color f i g) = f i (val g) :=
        (q.equation g m i (List.mem_filter.mpr ⟨s,e.1⟩) trivial e.2.1.1.1.1
          (by simpa using e.2.1.2) (by simpa using e.2.2)).symm
      obtain ⟨l1,r1⟩ := p.closed g m _ s (Bool.and_eq_true_iff.mp e.1).1
      refine ⟨⟨k _ l l1,k _ r r1,u⟩,?_⟩
      intro x y v
      rw [List.map_cons,List.cons_append,a]
      rcases List.mem_cons.mp y with rfl|y
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (k _ y v)
    next e =>
      refine ⟨u,?_⟩
      intro x y d
      rcases List.mem_cons.mp y with rfl|y
      · by_cases z : val g ∈ stage F
        · exact List.mem_append.mpr (.inr (seedInk q s z))
        have wt : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
        by_cases o : pass F f i (val g)
        · exact List.mem_append.mpr (.inr (b _ wt (.inr o) d z))
        by_cases j : val g ∈ box (stage F) i F
        · exact List.mem_append.mpr (.inr (b _ wt (.inl j) d z))
        by_cases n : f i (val g) = 0
        · rw [n];exact List.mem_append.mpr (.inr List.mem_cons_self)
        by_cases free : f i (val g) ∈ stage H
        · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl free))))
        have j1 : privateAt F i g := by simp [privateAt,d,j]
        have a := q.equation g m i (List.mem_filter.mpr ⟨s,j1⟩) trivial n free o
        obtain ⟨l1,r1⟩ := p.closed g m _ s d
        by_cases v1 : f i g.1 = 0
        · simpa [a,v1] using k _ r r1
        by_cases v2 : f i g.2 = 0
        · simpa [a,v2] using k _ l l1
        simp only [tax,Bool.and_eq_true,bne_iff_ne] at e
        exact (e ⟨j1,⟨⟨⟨n,v1⟩,v2⟩,by simpa using free⟩,by simpa using o⟩).elim
      exact k _ y d

theorem basic (F : List Gate) (a : ¬dropHigh i) : stocked F H f i := by
  have y := (boxInfo (stage F) i F).2.1
  rw [if_neg a] at y
  intro x _ m _ n
  rcases m with m|m
  · exact (n (y ▸ m)).elim
  simp [pass,a] at m

theorem ready (p : Valid F) (q : WithBase F H whole f) (s : i ∈ positions) : stocked F H f i := by
  by_cases a : dropHigh i
  · have z : i = 1 ∨ i = 4 := by simpa [dropHigh] using a
    have m1 : i-1 ∈ positions := by rcases z with rfl|rfl <;> decide
    have m2 : ¬dropHigh (i-1) := by rcases z with rfl|rfl <;> decide
    intro x r m u n
    have agreement : usedAt F (i-1) x ∧ f i x = f (i-1) x ∧ f i x &&& stripe i = 0 := by
      rcases m with m|m
      · refine ⟨?_,q.handoff i s trivial a x m u n⟩
        rcases z with rfl|rfl
        · exact borrowed (i:=0) (.inl rfl) m u
        exact borrowed (i:=3) (.inr rfl) m u
      simpa [pass,a,and_assoc] using m
    obtain ⟨u1,d,e⟩ := agreement
    have k := (run p q m1 (basic F m2) (List.Subset.refl _) p.ok.1).2 _ r u1
    rw [Bundle.plain _ m2,←d] at k
    by_cases v : f i x = 0
    · rw [v];exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr;right
    rw [Bundle.carry,if_pos a]
    exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp k).imp_right
      (fun b => (List.mem_cons.mp b).resolve_left v)),beq_iff_eq.mpr e⟩
  exact basic _ a

theorem baseOK (p : Valid F) (w : wellFormed H) (a : Fresh H) (q : WithBase F H whole f) : Bundle.Valid (build F H f) := by
  have r (i) (a : i ∈ positions) := run p q a (ready p q a) (List.Subset.refl _) p.ok.1
  refine ⟨w,a,fun i s => (r i s).1,?_⟩
  intro i s x m
  have k := (r i s).2 x (p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) (selected m)
  rw [q.finish _ s trivial _ m] at k
  exact k


theorem chargedCost (p : Valid F) (w : wellFormed H) (a : Fresh H)
    (q : WithBase F H whole f) :
    88 + kept F + Lens.saving F (tax F H f) ≤ routedCost F + kept H := by
  have k := Bundle.cost88 (baseOK p w a q)
  have eq : Bundle.size (build F H f) = fun i =>
      (F.filter fun g => privateAt F i g && tax F H f i g).length := by
    funext i;simp [Bundle.size,build,runInk]
  rw [Bundle.totalCost,eq] at k
  rw [Lens.bill F (tax F H f)]
  change 88 ≤ kept H + _ at k
  omega

theorem price (p : Valid F) (q : Legal F whole f) :
    88 + Lens.saving F (active F f) ≤ routedCost F := by
  have v := chargedCost p p.ok.1 p.fr q
  unfold active;omega
#print axioms chargedCost
#print axioms price

end
end MC.Cut.Strip.Flow
