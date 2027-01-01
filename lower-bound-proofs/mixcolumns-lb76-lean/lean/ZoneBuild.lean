import ZoneHull
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
variable {W U : Word} {Q : List Gate}

def rebuild : List Gate → Word → List Gate
  | [], _ => []
  | g::F, W => (dueNow F W).map (fragment g) ++ rebuild F (needs g F W)

def ledger : List Gate → Word → List (Gate × Word)
  | [], _ => []
  | g::F, W => (g,dueNow F W) :: ledger F (needs g F W)

structure Plan (F : List Gate) (W : Word) (Q : List Gate) : Prop where
  wf : wellFormed Q
  fresh : Fresh Q
  closed : ClosedAt Q
  dest : W ⊆ wires Q
  accounted : ∀ x ∈ wires Q, ready F x

theorem addParts (s : Supported (g::F) W) (a : Plan F (needs g F W) Q)
    (n : U.Nodup) (m : U ⊆ dueNow F W) :
    Plan (g::F) (U ++ needs g F W) (U.map (fragment g) ++ Q) ∧
    (U.map (fragment g) ++ Q).map val = U ++ Q.map val := by
  induction U with
  | nil =>
    refine ⟨⟨a.wf,a.fresh,a.closed,a.dest,?_⟩,rfl⟩
    intro x v
    obtain ⟨y,t,k⟩ := List.any_eq_true.mp (a.accounted x v)
    exact List.any_eq_true.mpr ⟨y,List.mem_cons_of_mem _ t,k⟩
  | cons x U ih =>
    obtain ⟨r,l⟩ := List.cons_subset.mp m
    obtain ⟨e,h⟩ := List.nodup_cons.mp n
    obtain ⟨b,d⟩ := ih h l
    obtain ⟨t,v,z⟩ := neededHere s r
    let A := U.map (fragment g) ++ Q
    have mem {y} (p : y ∈ [(fragment g x).1,(fragment g x).2]) : y ∈ wires A :=
      b.dest (List.mem_append.mpr (.inr (mem_distinct.mpr (List.mem_append.mpr
        (.inr (List.mem_flatMap.mpr ⟨x,r,p⟩))))))
    have notYet : x ∉ wires A := by
      intro u
      rw [wires,d,List.append_assoc] at u
      have u1 := (List.mem_append.mp u).resolve_left e
      have u2 := a.accounted _ u1
      rw [z] at u2;contradiction
    simp only [List.map_cons,List.cons_append]
    refine ⟨⟨wf_cons.mpr ⟨⟨mem List.mem_cons_self,mem (List.mem_cons_of_mem _ List.mem_cons_self)⟩,
      b.wf⟩,⟨by rw [v];exact notYet,b.fresh⟩,?_,?_,?_⟩,?_⟩
    · intro k u j o q
      rcases List.mem_cons.mp u with rfl|y
      · rw [v] at q
        exact ⟨projectIn o q _,projectIn o q _⟩
      exact b.closed _ y _ o q
    · rw [wires_cons,v]
      exact List.cons_subset.mpr ⟨List.mem_cons_self,fun _ p => List.mem_cons_of_mem _ (b.dest p)⟩
    · intro y u
      rw [wires_cons,v] at u
      rcases List.mem_cons.mp u with rfl|l
      · exact List.any_eq_true.mpr ⟨val g,List.mem_cons_self,beq_iff_eq.mpr t⟩
      exact b.accounted y l
    rw [v,d]

theorem build (w : wellFormed F) (n : W.Nodup) (s : Supported F W) :
    Plan F W (rebuild F W) := by
  induction F generalizing W with
  | nil =>
    exact ⟨rfl,True.intro,fun _ m => by contradiction,initial s,fun _ m => readyWire m⟩
  | cons g F ih =>
    have a := ih (wf_cons.mp w).2 (distinct_nodup _) (supportedNext w s)
    obtain ⟨q,_⟩ := addParts s a (n.filter _) (List.Subset.refl _)
    rw [rebuild]
    refine ⟨q.wf,q.fresh,q.closed,?_,q.accounted⟩
    intro x m
    apply q.dest
    by_cases p : ready F x
    · exact List.mem_append.mpr (.inr (mem_distinct.mpr (List.mem_append.mpr
        (.inl (List.mem_filter.mpr ⟨m,p⟩)))))
    exact List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨m,by simp [p]⟩))

theorem initialSupport (h : Computes F) : Supported F outputs := by
  intro x m
  exact ⟨bne_iff_ne.mp (List.all_eq_true.mp (show outputs.all (fun y => y != 0) by native_decide)
    _ m), readyWire (h.2 _ m)⟩

theorem reconstruction (h : Computes F) : Local (rebuild F outputs) := by
  have q := build h.1 (show outputs.Nodup by native_decide) (initialSupport h)
  exact ⟨⟨q.wf,fun _ m => q.dest m⟩,q.fresh,q.closed⟩

theorem reprice (h : Computes F) : 85 ≤ (rebuild F outputs).length :=
  local85 (reconstruction h)

#print axioms MC.Cut.Strip.Zones.reconstruction
#print axioms MC.Cut.Strip.Zones.reprice
end MC.Cut.Strip.Zones
