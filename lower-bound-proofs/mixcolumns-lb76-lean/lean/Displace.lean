import JointView
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask}

def erased (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (remnant F B).filter fun g => !live F M g
def altered (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (F.filter (across F whole B)).filter (fun g => mustPay M g && live F M g)

theorem reachWire (p : Valid F) (a : reaches F B x) : x ∈ wires F := by
  obtain ⟨i,s,_,y,t,l⟩ := a
  by_cases u : x = y
  · subst x;exact p.ok.2 _ ((Zones.zoneSeeds _ s).2.2 t)
  obtain ⟨g,m,h,_⟩ := Lens.childPath l u
  rcases h with rfl|rfl
  · exact (Flow.parents p m).1
  exact (Flow.parents p m).2

/-- Trace a foreign bit back to the first erased gate. -/
theorem loses (p : Valid F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x) :
    ∃ g ∈ F, onSide F B g ∧ ¬ live F M g := by
  apply Classical.byContradiction;intro bad
  apply a
  refine ancestors (P:=fun y => reaches F B y → y ∉ stage F → y &&& M = y)
    p.ok.1 (fun y m _ _ v => (v ((stageInfo p.fr).1 m)).elim) ?_ (reachWire p r) r n
  intro g m u v z h
  have k : live F M g := Classical.byContradiction fun t =>
    bad ⟨g,m,decide_eq_true ⟨h,z⟩,t⟩
  obtain ⟨j,d,_⟩ := of_decide_eq_true k
  have q := follow m z
  have l : g.1 &&& M = g.1 := by
    by_cases b : g.1 ∈ stage F
    · exact (stageProject p w (List.mem_cons_of_mem _ b)).resolve_left j
    exact u q.1 b
  have t : g.2 &&& M = g.2 := by
    by_cases b : g.2 ∈ stage F
    · exact (stageProject p w (List.mem_cons_of_mem _ b)).resolve_left d
    exact v q.2 b
  unfold val;bv_decide

theorem lessBill (F : List Gate) (B : Nat → Bool) (M : Mask)
    (m : g ∈ F) (u : onSide F B g) (h : ¬ live F M g) :
    bill B (mapped F M) < bill B (cone F) := by
  obtain ⟨z,i,t,k,y⟩ := of_decide_eq_true u
  have a : g ∈ cone F (block i) := List.mem_filter.mpr ⟨m,decide_eq_true ⟨z,i,t,by simp,y⟩⟩
  have v : (mapped F M (block i)).length < (cone F (block i)).length := by
    rw [mapped,List.length_map]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨_,a,h⟩
  unfold bill
  suffices ∀ L : List Nat, (L.map fun i => (mapped F M i).length).sum +
      (if block i ∈ L then 1 else 0) ≤ (L.map fun i => (cone F i).length).sum from by
    have b := this (blocks.filter B)
    rw [if_pos (List.mem_filter.mpr ⟨blockMem t,k⟩)] at b
    exact b
  intro L; induction L with
  | nil => simp
  | cons j L ih =>
    have u : (mapped F M j).length ≤ (cone F j).length := by
      rw [mapped,List.length_map];exact List.length_filter_le _ _
    simp only [List.map_cons,List.sum_cons,List.mem_cons]
    by_cases e : block i = j
    · subst j;rw [if_pos (.inl rfl)];omega
    simp only [e,false_or];omega

theorem projectAccount (F : List Gate) (B : Nat → Bool) (M : Mask) :
    (rebuild F B M).length + (erased F B M).length ≤ alone F B + (altered F B M).length := by
  have s := splitLength F B
  rw [show alone F B = (remnant F B).length by unfold alone;omega]
  unfold rebuild erased remnant altered
  rw [List.length_map]
  have h (g : Gate) (a : onSide F B g) (u : wanted F (fun i => !B i) g) :
      across F whole B g := by
    obtain ⟨m,n⟩ := of_decide_eq_true a
    exact acrossIff.mpr ⟨m,n,(of_decide_eq_true u).resolve_left m⟩
  suffices ∀ G : List Gate,
      (((G.filter (active F B M)).filter fun g => !across F whole B g || mustPay M g)).length +
      ((G.filter (fun g => !wanted F (fun i => !B i) g)).filter fun g => !live F M g).length ≤
      (G.filter (fun g => !wanted F (fun i => !B i) g)).length +
      ((G.filter (across F whole B)).filter (fun g => mustPay M g && live F M g)).length from this F
  intro G;induction G with
  | nil => simp
  | cons g G ih =>
    have r := h g
    simp only [List.filter_filter,active] at ih ⊢
    cases k : onSide F B g <;> cases l : live F M g <;> cases o : wanted F (fun i => !B i) g <;>
      cases a : across F whole B g <;> cases b : mustPay M g <;>
       simp [k,l,o,a,b] at r ⊢ <;> first | contradiction | omega

theorem displace (p : Least F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x) :
    (erased F B M).length < (altered F B M).length := by
  obtain ⟨g,m,u,h⟩ := loses p.valid w r n a
  have b := lessBill F B M m u h
  have d := projectAccount F B M
  obtain ⟨offer,s⟩ := mappedIn p.valid w
  apply Nat.lt_of_not_ge;intro v
  exact Nat.not_lt_of_ge (familyExchange p offer (rebuildOK p.valid w) s (by omega)) b

theorem findLivePaid (p : Least F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x) :
    ∃ g ∈ F, across F whole B g ∧ mustPay M g ∧ live F M g := by
  have u := displace p w r n a
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (Nat.zero_lt_of_lt u)
  obtain ⟨q,t⟩ := List.mem_filter.mp m
  obtain ⟨y,z⟩ := List.mem_filter.mp q
  exact ⟨g,y,z,Bool.and_eq_true_iff.mp t⟩

theorem findPaid (p : Least F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x) :
    ∃ g ∈ F, across F whole B g ∧ mustPay M g := by
  obtain ⟨g,m,c,t,_⟩ := findLivePaid p w r n a
  exact ⟨g,m,c,t⟩
#print axioms displace
end
end MC.Cut.Strip.Fold.Triad.Core
