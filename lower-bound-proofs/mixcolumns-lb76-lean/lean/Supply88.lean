import SupplyPrice
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
variable {G Q : List Gate} {I J S : Word} {A : Terms} {r : Dict} {d : Nat}

theorem forcePay (w : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (e : G.length = 13)
    (z0 : (0:Mask) ∈ I) (f : offer (G.map val ++ I) d) : finish (G.map val ++ I) d := by
  obtain ⟨A,r,h,k,l,g⟩ := f
  have n := allFour w o p e z0 h (fun t m => (k _ m).1)
  have ev : ∀ t ∈ A, even t.1 := by
    intro t m
    apply Classical.byContradiction;intro b
    have t0 := List.perm_cons_erase m
    have v := shiftHit (permHit t0 h) t.1
    have u : hit ((A.erase t).map (adjust t.1)) := by
      intro i j
      rw [←v _ j,List.map_cons]
      have d : (adjust t.1 t).1 = 0 := by simp [adjust,b]
      change _ = ((if (adjust t.1 t).1.getLsbD i then _ else 0) ^^^
        read ((A.erase t).map (adjust t.1)) i) &&& imageMask
      rw [d];simp
    have m1 := allFour w o p e z0 u (by
      intro x a
      obtain ⟨y,q,rfl⟩ := List.mem_map.mp a
      exact (k y (t0.symm.subset (List.mem_cons_of_mem _ q))).1)
    rw [List.length_map] at m1
    have y := t0.length_eq;rw [List.length_cons] at y;omega
  obtain ⟨r1,r2⟩ := g (by omega)
  have l := r2 (needLabels h (fun _ m => (k _ m).2) ev)
  obtain ⟨H,u,t,v⟩ := mergeFive h k (List.mem_append.mpr (.inr z0)) r1 (by omega) ev
  exact ⟨H,Nat.le_trans u l,t,v⟩
#print axioms forcePay
end MC.Cut.Strip.Supply
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G F : List Gate} {x : Mask} {i : Nat}
noncomputable section
open Classical

theorem getOffer (p : Valid F) (m : delta F 4 ≤ 1 ∨ delta F 4 = 2 ∧ near F 4) :
    Supply.offer (available3 F) (delta F 4) := by
  obtain ⟨Q,w,o,k⟩ := insideRun p (j:=4) (by decide)
  refine Supply.offerFrom w o (stageInfo p.fr).2.2.1 ?_
    ?_ ?_ m
  · intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inr (by simp)
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    exact y _ (List.mem_filter.mp t).1
  · intro x v _
    rcases List.mem_cons.mp v with rfl|v
    · exact List.mem_append.mpr (.inr List.mem_cons_self)
    obtain ⟨b,y⟩ := List.mem_filter.mp v
    refine from3 p (List.Subset.refl _) ?_ (.inl (borrowed (i:=3) (.inr rfl) b y))
    rcases (boxInfo (stage F) 4 F).2.2 _ b with h|⟨g,h,rfl,_⟩
    · exact (stageInfo p.fr).2.1 h
    exact tailVal (List.mem_map_of_mem h)
  rw [delta,show billAt 4 = 14 by decide,feeAt,if_pos (by decide),if_pos (by decide),
    (budgets _).2.2.1,Nat.add_zero,k]
  omega



/-- The entire route count reaches 88 in every fresh forward circuit.
Sharing can still charge one physical gate more than once. -/
theorem route88 (p : Valid F) : 88 ≤ routedCost F := by
  have b := route87 p
  apply Nat.le_of_not_gt;intro k
  have c : routedCost F = 87 := by omega
  have n := (floor87 p c).1
  obtain ⟨w,o⟩ := run3 p
  obtain ⟨u,t⟩ := classify87 p c
  have m := getOffer p (by
    rcases t with t|t
    · exact .inl (Nat.le_of_eq t.1)
    exact .inr ⟨t.1,t.2.1⟩)
  exact u (Supply.forcePay w o (basic3 p) n List.mem_cons_self m)

theorem exactRoute88 : (∀ F, Valid F → 88 ≤ routedCost F) ∧
    Valid witness ∧ routedCost witness = 88 :=
  ⟨fun _ => route88, validWitness, countWitness.1⟩
#print axioms route88
#print axioms exactRoute88
end
end MC.Cut.Strip.Routes
