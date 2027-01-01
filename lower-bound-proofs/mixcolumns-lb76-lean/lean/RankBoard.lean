import JointRows

/- A rank payment for a changed stripe of an output group. -/
namespace MC.Cut.Strip.RankEdit
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums included)
open Joint
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {j t : Nat} {I J K L : Word} {A B : Board} {G D : List Gate}
variable {ρ : Mask → Mask} {x : Mask}

def distort (ρ : Mask → Mask) (A : Board) : Board := A.map fun p => (ρ p.1,p.2)

theorem changedFactor (w : containsAll I G) (o : ∀ x ∈ primary (col j), ρ x ∈ G.map val ++ I) :
    ∃ B D, Factor I (side (col j)) (distort ρ (col j)) B D ∧
      (primary B).Nodup ∧ D.length + B.length ≤ G.length + 4 := by
  have m : primary (distort ρ (col j)) ⊆ G.map val ++ I := by
    intro x h
    obtain ⟨p,y,rfl⟩ := List.mem_map.mp h
    obtain ⟨q,u,rfl⟩ := List.mem_map.mp y
    exact o _ (List.mem_map_of_mem (f:=Prod.fst) u)
  have a := factor w m
  rw [show side (distort ρ (col j)) = side (col j) by rfl,
      show (distort ρ (col j)).length = 4 by rfl] at a
  exact a

def parts (t : Nat) (B : Board) : Word :=
  (B.filter (fun p => nib t p.1 != 0)).map fun p => p.1 &&& stripe t

theorem rowParts (s : t ∈ positions) (B : Board) (i : Nat) :
    rowAt B i &&& stripe t ∈ sums (parts t B) := by
  induction B with
  | nil => simpa [rowAt,Reverse.flip,pull] using Innovations.zero (parts t [])
  | cons p B ih =>
    change ((if p.2.getLsbD i then p.1 else 0) ^^^ rowAt B i) &&& stripe t ∈ _
    have l : parts t B ⊆ parts t (p::B) := by
      unfold parts;rw [List.filter_cons];split
      · exact fun _ h => List.mem_cons_of_mem _ h
      exact List.Subset.refl _
    have u : rowAt B i &&& stripe t ∈ sums (parts t (p::B)) :=
      included (fun _ m => memberSum (l m)) ih
    split
    · have y : p.1 &&& stripe t ∈ sums (parts t (p::B)) := by
        by_cases n : nib t p.1 = 0
        · have z := extract t s p.1 0 (n.trans (nib0 t).symm)
          rw [z];simpa using Innovations.zero (parts t (p::B))
        apply memberSum;rw [parts,List.filter_cons,if_pos (bne_iff_ne.mpr n)]
        exact List.mem_cons_self
      rw [show (p.1 ^^^ rowAt B i) &&& stripe t =
        (p.1 &&& stripe t) ^^^ (rowAt B i &&& stripe t) by bv_decide]
      exact Innovations.add y u
    simpa using u

theorem readRow (s : j ∈ positions) (m : x ∈ primary (col j)) (ρ : Mask → Mask) :
    ∃ i, rowAt (distort ρ (col j)) i = ρ x := by
  have single : ∀ j ∈ positions, ∀ n ∈ [j,j+8,j+16,j+24],
      (unit j).getLsbD n = decide (n=j) ∧
      (unit (j+8)).getLsbD n = decide (n=j+8) ∧
      (unit (j+16)).getLsbD n = decide (n=j+16) ∧
      (unit (j+24)).getLsbD n = decide (n=j+24) := by native_decide
  have u := single j s
  change x ∈ [row j,row (j+8),row (j+16),row (j+24)] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have r (i) (h : i ∈ [j,j+8,j+16,j+24]) :
      rowAt (distort ρ (col j)) i =
        (if i=j then ρ (row j) else 0) ^^^ ((if i=j+8 then ρ (row (j+8)) else 0) ^^^
        ((if i=j+16 then ρ (row (j+16)) else 0) ^^^ (if i=j+24 then ρ (row (j+24)) else 0))) := by
    obtain ⟨a,b,c,d⟩ := u i h
    simp [rowAt,distort,col,Reverse.flip,pull,a,b,c,d]
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨j,by rw [r j (by simp)];simp⟩
  · exact ⟨j+8,by rw [r _ (by simp)];simp⟩
  · exact ⟨j+16,by rw [r _ (by simp)];simp⟩
  · exact ⟨j+24,by rw [r _ (by simp)];simp⟩

/-- A rank loss needs independent generators. Contributions may cancel and repeat. -/
theorem rankBill (s : j ∈ positions) (a : t ∈ positions)
    (h : Factor I (side (col j)) (distort ρ (col j)) B D)
    (c : K ⊆ primary (col j)) (ind : IndependentAt (stripe t) K)
    (e : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& stripe t ∈ sums L) :
    K.length ≤ (tile t j B).length + L.length := by
  have z := rankOf (K:=parts t B ++ L) ind (by
    intro x m
    obtain ⟨i,w⟩ := readRow s (c m) ρ
    rw [sameRows h.mat] at w
    have u := rowParts a B i
    rw [w] at u
    have u1 : ρ x &&& stripe t ∈ sums (parts t B ++ L) :=
      included (fun _ n => memberSum (List.mem_append_left _ n)) u
    have v1 : (x ^^^ ρ x) &&& stripe t ∈ sums (parts t B ++ L) :=
      included (fun _ n => memberSum (List.mem_append_right _ n)) (e _ (c m))
    rw [show x &&& stripe t = (ρ x &&& stripe t) ^^^ ((x ^^^ ρ x) &&& stripe t) by bv_decide]
    exact Innovations.add u1 v1)
  simpa only [List.length_append,parts,tile,List.length_map] using z

theorem viewStable (s : t ∈ positions)
    (h : Factor I (side (col j)) (distort ρ (col j)) B D)
    (q : ∀ x ∈ primary (col j), (x ^^^ ρ x) &&& stripe t = 0) :
    mat (tile t j B) = MC.Cut.view t j (col j) := by
  have k : lift (stripe t) (distort ρ (col j)) = lift (stripe t) (col j) := by
    rw [lift,distort,List.map_map,lift]
    apply List.map_congr_left;intro p m
    have r := q _ (List.mem_map_of_mem (f:=Prod.fst) m)
    change (ρ p.1 &&& stripe t,p.2) = (p.1 &&& stripe t,p.2)
    exact Prod.ext (by bv_decide) rfl
  have bit : ∀ t ∈ positions, (stripe t).getLsbD t ∧ (stripe t).getLsbD (t+8) ∧
      (stripe t).getLsbD (t+16) ∧ (stripe t).getLsbD (t+24) := by native_decide
  have r (i) (v : (stripe t).getLsbD i) : pull B i = pull (col j) i := by
    have b := congrArg (fun A => pull A i) k
    dsimp only at b
    rwa [pullLift,pullLift,if_pos v,if_pos v,h.mat] at b
  obtain ⟨a,b,c,d⟩ := bit _ s
  rw [see];unfold MC.Cut.view;rw [r _ a,r _ b,r _ c,r _ d]
end MC.Cut.Strip.RankEdit
