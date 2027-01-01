import StripFrontier
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3000000
set_option maxRecDepth 7300
variable {F T G : List Gate} {U : Word} {tag : Gate → Mask}

def overhead (F : List Gate) (tag : Gate → Mask) :=
  unused F + unusedGates F tag + (positions.map (surplus F tag)).sum

/-- Exact comparison between excess live appearances and the three
kinds of slack. Natural subtraction is justified at every position. -/
theorem exactCost (p : Forward F U) (eq : U = F.map tag) :
    F.length + duplicates F tag = 83 + overhead F tag := by
  have sums (s : List Nat) (v : s ⊆ positions) :
      (s.map billAt).sum + (s.map (surplus F tag)).sum = (s.map (feeAt (stage F))).sum +
        (s.map (volume F tag)).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have l := positionBound p eq a
      have k := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [surplus];omega
  have w := sums positions (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at w
  have b := Nat.le_trans (feesAt _) (stageInfo p.fr).2.2.2.2
  rw [← transfer,recount,overhead,unused];omega

theorem traceExact (p : Forward F U) (eq : U = F.map tag) :
    ∃ K, Paths F tag K ∧ K.length = duplicates F tag ∧
      F.length + K.length = 83 + overhead F tag := by
  obtain ⟨L,h,k,v⟩ := certificates p eq
  refine ⟨L.take (duplicates F tag),⟨h.take,fun _ u => k _ (List.mem_of_mem_take u)⟩,?_,?_⟩
  · rw [List.length_take,Nat.min_eq_left v]
  rw [List.length_take,Nat.min_eq_left v];exact exactCost p eq

theorem necessary (h : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a U tag K, Ports.Candidate88 F T e a ∧ F.length ≤ G.length ∧
      Conditions false F T U tag ∧ Detail F tag ∧ Paths F tag K ∧ K.length = duplicates F tag ∧
      F.length + K.length = 83 + overhead F tag ∧ overhead F tag ≤ 4 + K.length ∧
      (F.length ≤ 76 → 7 + overhead F tag ≤ K.length) := by
  obtain ⟨F,T,e,a,U,f,c,w,s,d⟩ := below88 h n
  obtain ⟨K,u,l,b⟩ := traceExact (direct s.pair) s.tags
  exact ⟨F,T,e,a,U,f,K,c,w,s,d,u,l,b,by omega,by omega⟩

theorem sharp :
    overhead witness Example.tag = 5 ∧ duplicates witness Example.tag = 0 := by native_decide
#print axioms MC.Cut.Strip.exactCost
#print axioms MC.Cut.Strip.traceExact
#print axioms MC.Cut.Strip.necessary
#print axioms MC.Cut.Strip.sharp
end MC.Cut.Strip
