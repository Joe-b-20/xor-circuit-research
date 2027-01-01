import StripDirect
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2600000
set_option maxRecDepth 7400
variable {F : List Gate} {U I : Word} {tag : Gate → Mask} {j : Nat} {f : Test}

-- Only a forward record is needed for balance and re-evaluation.
-- These variants drop the transpose hypotheses of CutErase and CutPenalty.
theorem flowEq (p : Forward F U) (eq : U = F.map tag) :
    vector (supply false F tag) = vector (demand false F tag) := by
  have q := decompose p.recd eq
  rw [originKey] at q
  rw [supply,Ports.demand,vecJoin,vecJoin]
  funext x
  have j := congrFun q x
  simp only [addV] at j ⊢
  bv_decide

theorem agreeForward (p : Forward F U) (eq : U = F.map tag)
    (s : j ∈ positions) (z : Zero f inputs)
    (q : ∀ g ∈ F, onSite j (tag g) → parity f (eqn g) = false) :
    Zero f (primary (col j)) := by
  have a := silent p.recd eq (wiresND p.fr) (fun _ m => allWires p.ok.1 m) q
  obtain ⟨e,u⟩ := named j s
  rw [e]
  intro x m
  obtain ⟨k,v,rfl⟩ := List.mem_map.mp m
  obtain ⟨b,c,o⟩ := u k v
  have r := response (wiresND p.fr) b z
  unfold MC.Dual.read at r
  rw [if_neg c,o,bitZero a v,List.contains_iff_mem.mpr (p.ok.2 b),Bool.true_and] at r
  exact r.symm

theorem unchangedForward (p : Forward F U) (eq : U = F.map tag)
    (s : j ∈ positions) {a : Mask → Mask} (z : ∀ x ∈ inputs, a x = x)
    (q : gatesOK j tag F a) : ∀ x ∈ primary (col j), a x = x := by
  intro x m
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  let f : Test := fun y => (a y).getLsbD i ^^ y.getLsbD i
  have h : Zero f inputs := fun y u => by simp [f,z y u]
  have w : ∀ g ∈ F, onSite j (tag g) → parity f (eqn g) = false := by
    intro g r b
    simp only [parity,eqn,List.foldr_cons,List.foldr_nil,f,q g r b]
    unfold val;bv_decide
  have d := agreeForward p eq s h w x m
  unfold f at d;bv_decide
theorem usableForward (p : Forward F U) (eq : U = F.map tag)
    (inc : inputs ⊆ I) (k : Sealed I F) (s : j ∈ positions) :
    ∃ Q : List Gate, containsAll (0::I) Q ∧ primary (col j) ⊆ Q.map val ++ (0::I) ∧
      Q.length + saving I F tag j ≤ portion I tag F j := by
  obtain ⟨a,Q,r,l,b,w,n,t⟩ := rerun p.ok.1 p.fr inc k tag j
  have z : ∀ x ∈ inputs, a x = x := fun x m => b x (List.mem_append.mpr (.inr m)) (inc m)
  have dest : ∀ x ∈ primary (col j), x ∈ wires F := by
    rw [(named j s).1]
    intro x m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    exact p.ok.2 ((named j s).2 i u).1
  have zero (x) (h : dead I F tag j x) : a x = 0 := by
    obtain ⟨q,u⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨g,m,d⟩ := List.any_eq_true.mp u
    obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp d
    rw [← beq_iff_eq.mp e] at q ⊢
    exact n g m (by simpa using q) (by simpa using c)
  refine ⟨Q,r,fun {x} m => by
    have l1 := l x (dest x m)
    rw [unchangedForward p eq s z w _ m] at l1
    exact l1,?_⟩
  rw [t]
  apply disjoint
  · exact fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact fun _ h => (Bool.and_eq_true_iff.mp h).1
  intro g u v
  obtain ⟨f,e⟩ := Bool.and_eq_true_iff.mp u
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).2 with d|d
  · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp f).2 (zero _ d)
  exact bne_iff_ne.mp e (zero _ d)

end MC.Cut.Strip
