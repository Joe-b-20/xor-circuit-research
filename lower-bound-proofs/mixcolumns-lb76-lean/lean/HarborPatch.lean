import HarborAllocation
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

/-- Every replacement for a used wire is available here. -/
def stockFor (F : List Gate) (ρ : Mask → Mask) (i : Nat) :=
  ((wires F).filter (usedAt F i)).map ρ ++ (0 :: stage F)

def Makes (I : Word) (i n : Nat) :=
  ∃ K : List Gate, containsAll I K ∧ K.length ≤ n ∧
    primary (col i) ⊆ K.map val ++ I

def Patch (F : List Gate) (ρ : Mask → Mask) (i n : Nat) := Makes (stockFor F ρ i) i n

theorem Build.finishOn {S : Nat → Word} (b : Build F P) (l : ∀ i ∈ positions, S i ⊆ Bundle.stock P i)
    (k : ∀ i ∈ positions, Makes (S i) i (B i)) :
    88 ≤ Bundle.totalCost P + (positions.map B).sum := by
  have u (i : Nat) : ∃ K : List Gate, i ∈ positions →
      containsAll (S i) K ∧ K.length ≤ B i ∧
      primary (col i) ⊆ K.map val ++ S i := by
    by_cases s : i ∈ positions
    · obtain ⟨K,w⟩ := k i s;exact ⟨K,fun _ => w⟩
    exact ⟨[],fun v => (s v).elim⟩
  let A := fun i => Classical.choose (u i)
  let Q : Bundle.Plan := ⟨P.root,fun i => A i ++ P.run i⟩
  have w (i) : (P.run i).map val ⊆ (Q.run i).map val := by
    simp only [Q,List.map_append];exact fun _ h => List.mem_append_right _ h
  have z (i) : Bundle.supply P i ⊆ Bundle.supply Q i :=
    extSupply (P:=P) (Q:=Q) (List.Subset.refl _) w i
  have t (i) (s : i ∈ positions) :
      S i ⊆ (P.run i).map val ++ Bundle.supply Q i := by
    intro x m
    exact List.mem_append.mpr ((List.mem_append.mp (l _ s m)).imp_right (fun u => z i u))
  have v : Bundle.Valid Q := by
    refine ⟨b.wf,b.fr,?_,?_⟩
    · intro i s
      exact appendRuns (Bundle.monoRun (b.ready i s) (z i))
        (Bundle.monoRun ((Classical.choose_spec (u i) s).1) (t i s))
    intro i s x m
    change x ∈ List.map val (A i ++ P.run i) ++ Bundle.supply Q i
    rw [List.map_append,List.append_assoc]
    exact List.mem_append.mpr ((List.mem_append.mp
      ((Classical.choose_spec (u i) s).2.2 m)).imp_right fun h => t i s h)
  have y (L : List Nat) (a : L ⊆ positions) :
      (L.map (Bundle.size Q)).sum ≤ (L.map (Bundle.size P)).sum + (L.map B).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      obtain ⟨s,d⟩ := List.cons_subset.mp a
      have e : (A i).length ≤ B i := (Classical.choose_spec (u i) s).2.1
      have h := ih d
      have z : Bundle.size Q i = (A i).length + Bundle.size P i := List.length_append
      simp only [List.map_cons,List.sum_cons,z];omega
  have h := Bundle.cost88 v
  have := y _ (List.Subset.refl _)
  unfold Bundle.totalCost at h ⊢
  change 88 ≤ kept P.root + _ at h;omega

theorem Build.stock (b : Build F P) (l : ∀ x ∈ wires F, Have F P x (ρ x))
    (i) (s : i ∈ positions) : stockFor F ρ i ⊆ Bundle.stock P i := by
  intro x m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨y,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,d⟩ := List.mem_filter.mp h
    exact (l _ a).localAt _ s d
  exact here P i (List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun v => b.cover v))

theorem Build.finish (b : Build F P) (l : ∀ x ∈ wires F, Have F P x (ρ x))
    (k : ∀ i ∈ positions, Patch F ρ i (B i)) :
    88 ≤ Bundle.totalCost P + (positions.map B).sum :=
  b.finishOn (b.stock l) k

/-- The physical bound has no cutoff on routed charges, path lengths,
number of affected blocks, operand weights, or entry masks. -/
theorem Edit.price (p : Valid F) (e : Edit F ρ)
    (k : ∀ i ∈ positions, Patch F ρ i (B i)) :
    88 + savings F ρ ≤ F.length + (positions.map B).sum := by
  obtain ⟨P,b,l,h⟩ := e.allocation p
  have := b.finish l k;omega

theorem haveOutput (p : Valid F) (ρ : Mask → Mask) (s : i ∈ positions)
    (u : x ∈ primary (col i)) : ρ x ∈ stockFor F ρ i :=
  List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 u),selected u⟩))

def diff (ρ : Mask → Mask) (x : Mask) := x ^^^ ρ x
def wrong (ρ : Mask → Mask) (i : Nat) :=
  (primary (col i)).filter fun x => ρ x != x
def damages (ρ : Mask → Mask) (i : Nat) := (wrong ρ i).length

theorem repairList (L : Word) (x1 : ∀ x ∈ L, ρ x ∈ I)
    (d : ∀ x ∈ L, diff ρ x ∈ I) :
    ∃ K : List Gate, containsAll I K ∧ K.length = L.length ∧ L ⊆ K.map val := by
  induction L with
  | nil => exact ⟨[],True.intro,rfl,List.Subset.refl _⟩
  | cons x L ih =>
    obtain ⟨K,h,y,z⟩ := ih (fun _ m => x1 _ (List.mem_cons_of_mem _ m))
      (fun _ m => d _ (List.mem_cons_of_mem _ m))
    refine ⟨(ρ x,diff ρ x)::K,⟨List.mem_append_right _ (x1 _ List.mem_cons_self),
      List.mem_append_right _ (d _ List.mem_cons_self),h⟩,congrArg Nat.succ y,?_⟩
    rw [List.map_cons,show val (ρ x,diff ρ x) = x from by simp only [val,diff];bv_decide]
    exact List.cons_subset.mpr ⟨List.mem_cons_self,fun _ e => List.mem_cons_of_mem _ (z e)⟩

theorem byKeys (has : ∀ x ∈ primary (col i), ρ x ∈ I) (u : containsAll I G)
    (d : ∀ x ∈ wrong ρ i, diff ρ x ∈ G.map val ++ I) :
    Makes I i (G.length + damages ρ i) := by
  obtain ⟨K,w,h,v⟩ := repairList (wrong ρ i)
    (fun _ y => List.mem_append_right _ (has _ (List.mem_filter.mp y).1)) d
  refine ⟨K ++ G,appendRuns u w,by rw [List.length_append,h,damages];omega,?_⟩
  intro x m
  by_cases z : ρ x = x
  · exact List.mem_append_right _ (by simpa only [z] using has _ m)
  rw [List.map_append]
  exact List.mem_append_left _ (List.mem_append_left _ (v (List.mem_filter.mpr
    ⟨m,bne_iff_ne.mpr z⟩)))

end
end MC.Cut.Strip.Harbor
