import StrictShare
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
/-- Number of new values when the entire initial pool I can be reused. -/
def distinctNew (I : Word) : Word → Word
  | [] => []
  | x::xs => if x ∈ xs ++ I then distinctNew I xs else x::distinctNew I xs

theorem newSpec (I xs : Word) : (distinctNew I xs).Nodup ∧
    (∀ x, x ∈ distinctNew I xs ↔ x ∈ xs ∧ x ∉ I) ∧
    (distinctNew I xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [distinctNew]
  | cons y xs ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [distinctNew,List.length_cons]
    split
    next h =>
      refine ⟨a,fun x => ?_,by omega⟩
      rw [b,List.mem_cons]
      have := List.mem_append.mp h
      grind
    next h =>
      rw [List.length_cons,List.nodup_cons,b]
      simp only [List.mem_append,not_or] at h
      refine ⟨⟨fun z => h.1 z.1,a⟩,fun x => ?_,by omega⟩
      rw [List.mem_cons,List.mem_cons,b];grind

def compress (I : Word) : List Gate → List Gate
  | [] => []
  | g::G => if val g ∈ G.map val ++ I then compress I G else g::compress I G

theorem compressMap (I : Word) (G : List Gate) :
    (compress I G).map val = distinctNew I (G.map val) := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [compress,List.map_cons,distinctNew];split
    · exact ih
    rw [List.map_cons,ih]

theorem keptValues (I : Word) (G : List Gate) :
    G.map val ++ I ⊆ (compress I G).map val ++ I := by
  rw [compressMap]
  intro x m
  by_cases h : x ∈ I
  · exact List.mem_append.mpr (.inr h)
  exact List.mem_append.mpr (.inl (((newSpec I _).2.1 x).mpr ⟨(List.mem_append.mp m).resolve_right h,h⟩))

theorem compressOK {I : Word} (w : containsAll I L) : containsAll I (compress I L) := by
  induction L with
  | nil => trivial
  | cons g L ih =>
    obtain ⟨a,b,c⟩ := w
    rw [compress];split
    · exact ih c
    exact ⟨keptValues I _ a,keptValues I _ b,ih c⟩

/-- Anything computed for an unselected output, and all stage values, are free. -/
def free (F : List Gate) (B : Nat → Bool) :=
  (outside F B).map val ++ (0 :: inputs)
def cost (F : List Gate) (B : Nat → Bool) (L : List Gate) :=
  (distinctNew (free F B) (L.map val)).length

def complete (F : List Gate) (B : Nat → Bool) (L : List Gate) :=
  containsAll (free F B) L ∧
    ∀ i ∈ positions, B (block i) → primary (col i) ⊆ L.map val ++ free F B

theorem MinimumValid (m : Minimum F) : Valid F :=
  ⟨m.1, freshLeast (asRun m.1) (leastBoth m)⟩

theorem residual (p : Minimum F) (w : complete F B L) : alone F B ≤ cost F B L := by
  let K := compress (free F B) L
  obtain ⟨a,_,b⟩ := outsideOK (MinimumValid p) B
  have h : containsAll (0::inputs) (K ++ outside F B) := ready a (compressOK w.1)
  have t : outputs ⊆ (K ++ outside F B).map val ++ (0::inputs) := by
    intro x m
    obtain ⟨i,u,v⟩ := List.mem_flatMap.mp (outputCover m)
    rw [List.map_append,List.append_assoc]
    by_cases z : B (block i)
    · exact keptValues (free F B) L (w.2 i u z v)
    exact List.mem_append.mpr (.inr (b _ u z v))
  obtain ⟨G,c,_,d,_⟩ := assemble h t
  have := p.2 G c
  have e : K.length = cost F B L := by
    rw [cost,←compressMap,List.length_map]
  rw [List.length_append,e] at d
  unfold alone;omega

theorem reusable {D : Nat → List Gate} (p : Minimum F) (w : Offers F B D) :
    alone F B ≤ cost F B (basket B D) := by
  have a := (outsideOK (MinimumValid p) B).2.1
  apply residual p
  refine ⟨Bundle.monoRun (basketOK w) a,?_⟩
  intro i s z x q
  have v := blockMem s
  exact List.mem_append.mpr ((List.mem_append.mp ((w _ v z).2 i s rfl q)).imp
    (fun x => List.map_subset val (offerMember v z) x) (fun x => a x))

/-- We can always pay the lower bound by keeping just the exclusive gates. -/
def remnant (F : List Gate) (B : Nat → Bool) :=
  F.filter (fun g => !wanted F (fun r => !B r) g)

theorem splitLength (F : List Gate) (B : Nat → Bool) :
    (remnant F B).length + (outside F B).length = F.length := by
  unfold remnant outside
  generalize wanted F (fun r => !B r) = P
  induction F with
  | nil => rfl
  | cons g F ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    cases P g <;> simp <;> omega

theorem residualExact (p : Minimum F) (B : Nat → Bool) :
    complete F B (remnant F B) ∧ cost F B (remnant F B) = alone F B := by
  have t : complete F B (remnant F B) := by
    have a : ∀ G : List Gate, G ⊆ F →
        wires G ⊆ (G.filter (fun g => !wanted F (fun r => !B r) g)).map val ++ free F B := by
      intro G s x m
      rcases List.mem_append.mp m with u|u
      · obtain ⟨g,n,rfl⟩ := List.mem_map.mp u
        by_cases k : wanted F (fun r => !B r) g
        · exact List.mem_append.mpr (.inr (List.mem_append.mpr
            (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨s n,k⟩)))))
        exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨n,by simp [k]⟩)))
      exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ u))))
    refine ⟨?_, fun i s _ _ m => a F (List.Subset.refl F) (p.1.2 _ ((Zones.zoneSeeds _ s).2.2 m))⟩
    suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
        containsAll (free F B) (G.filter (fun g => !wanted F (fun r => !B r) g)) from
      this F (List.Subset.refl F) p.1.1
    intro G
    induction G with
    | nil => exact fun _ _ => trivial
    | cons g G ih =>
      intro s h
      have u := (List.cons_subset.mp s).2
      obtain ⟨⟨l,r⟩,k⟩ := wf_cons.mp h
      rw [List.filter_cons];split
      · exact ⟨a G u l,a G u r,ih u k⟩
      exact ih u k
  refine ⟨t,Nat.le_antisymm ?_ (residual p t)⟩
  have y := (newSpec (free F B) ((remnant F B).map val)).2.2
  rw [List.length_map] at y
  have := splitLength F B
  unfold alone cost;omega
#print axioms residualExact
end
end MC.Cut.Strip.Fold.Triad.Core
