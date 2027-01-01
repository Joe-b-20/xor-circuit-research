import RankSites
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint Routes Lens Harbor Portals
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
noncomputable section
open Classical
variable {F : List Gate} {ρ : Mask → Mask} {g : Gate} {x : Mask} {i j t : Nat}

/-- Count a physical gate at most once for each stripe/group pair. -/
def hits (F : List Gate) (i t : Nat) (g : Gate) :=
  usedAt F i (val g) && (leak F g &&& stripe t != 0)

def keys (F : List Gate) (ρ : Mask → Mask) (i t : Nat) :=
  ((F.filter (removed F ρ)).filter (hits F i t)).map (fun g => leak F g &&& stripe t)

theorem skip (n : val g ∉ stage F) (r : leak F g &&& stripe t ≠ 0) : removed F ρ g := by
  apply decide_eq_true; refine ⟨n,?_⟩
  by_cases a : omitArm F g g.1
  · exact .inr (.inr (.inl (if_pos a)))
  by_cases b : omitArm F g g.2
  · exact .inr (.inr (.inr (.inl (if_pos b))))
  exact (r (by simp [leak,Harbor.lost,a,b])).elim

theorem spanKeys (p : Valid F) (e : Edit F ρ) (s : i ∈ positions) (t : Nat)
    (m : x ∈ primary (col i)) :
    (x ^^^ ρ x) &&& stripe t ∈ sums (keys F ρ i t) := by
  let P := fun y : Mask => usedAt F i y → Harbor.diff ρ y &&& stripe t ∈ sums (keys F ρ i t)
  have stable (y) (v : y ∈ stage F) : P y := by
    intro _
    simpa [Harbor.diff,e.stable _ v] using Innovations.zero (keys F ρ i t)
  suffices P x from this (selected m)
  apply ancestors (P:=P) p.ok.1 _ _ (p.ok.2 _ (over _ s m))
  · exact fun _ h _ => stable _ ((stageInfo p.fr).1 h)
  intro k h l r o
  by_cases n : val k ∈ stage F
  · exact stable _ n o
  obtain ⟨a,b⟩ := p.closed _ h _ s o
  have z : leak F k &&& stripe t ∈ sums (keys F ρ i t) := by
    by_cases v : leak F k &&& stripe t = 0
    · rw [v];exact Innovations.zero _
    apply memberSum
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h,skip n v⟩,
      Bool.and_eq_true_iff.mpr ⟨o,bne_iff_ne.mpr v⟩⟩)
  have w (A B : Mask) : (A ^^^ B) &&& stripe t = (A &&& stripe t) ^^^ (B &&& stripe t) := by bv_decide
  rw [e.delta h n,w,w]
  exact Innovations.add (Innovations.add (l a) (r b)) z

theorem distinctCharge {α : Type} (G : List α) (u v : α → Bool)
    (sep : ∀ a ∈ G, u a → v a → False) :
    (G.filter u).length + (G.filter v).length ≤ G.length := by
  induction G with
  | nil => simp
  | cons a G ih =>
    have m := ih (fun x h => sep _ (List.mem_cons_of_mem _ h))
    have n := sep a List.mem_cons_self
    rw [List.filter_cons,List.filter_cons]
    split <;> split <;> simp only [List.length_cons] <;> first | contradiction | omega | exact (n (by assumption) (by assumption)).elim

theorem separate37 (p : Valid F) (q : Band F 7) (ρ : Mask → Mask) :
    (keys F ρ 3 7).length + (keys F ρ 7 7).length ≤ savings F ρ := by
  rw [keys,keys,List.length_map,List.length_map]
  apply distinctCharge
  intro g m l r
  obtain ⟨u,w⟩ := List.mem_filter.mp m
  exact noCommon p q (by decide) (by decide : 3 ∈ positions) (by decide : 7 ∈ positions)
    (by decide) (tailVal (List.mem_map_of_mem u)) (of_decide_eq_true w).1
    (Bool.and_eq_true_iff.mp l).1 (Bool.and_eq_true_iff.mp r).1
end
end MC.Cut.Strip.RankEdit
