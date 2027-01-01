import FlowRigid
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {T : Mask}

def Split (T : Mask) (i j : Nat) (g : Gate) := rest i (val g) = T ∧ seeAt j (val g) = val g

theorem sameBlock (s : i ∈ positions) (t : j ∈ positions)
    (n : i ≠ j) (v : block i = block j) :
    (dropHigh j ∧ i = j-1) ∨ (dropHigh i ∧ j = i-1) :=
  (show ∀ a ∈ positions, ∀ b ∈ positions, a ≠ b → block a = block b →
    (dropHigh b ∧ a = b-1) ∨ (dropHigh a ∧ b = a-1) by native_decide) i s j t n v

theorem Exact.orient (q : Exact F T r) (m : g ∈ F) (u : i ∈ usesAt F g)
    (v : j ∈ usesAt F g) (n : i ≠ j) : Split T i j g ∨ Split T j i g := by
  obtain ⟨s,a⟩ := List.mem_filter.mp u
  obtain ⟨t,b⟩ := List.mem_filter.mp v
  have l := (Bool.and_eq_true_iff.mp a).1
  have z := (Bool.and_eq_true_iff.mp b).1
  by_cases y : block i = block j
  · rcases sameBlock s t n y with ⟨h,e⟩|⟨h,e⟩
    · subst i;exact .inl (q.inside h m u v).2
    subst j;exact .inr (q.inside h m v u).2
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have x := nonzero q.valid u
  have o := nonstage u
  by_cases c : block i = r
  · obtain ⟨e,f,_⟩ := q.exterior s t c (by omega) w x o l z
    exact .inl ⟨e,f⟩
  have d : block j = r := by
    apply Classical.byContradiction;intro e
    have h := atMostOne q.valid m
    exact n (uniq h (List.mem_filter.mpr ⟨u,decide_eq_true (q.clean s c)⟩)
      (List.mem_filter.mpr ⟨v,decide_eq_true (q.clean t e)⟩))
  obtain ⟨e,f,_⟩ := q.exterior t s d c w x o z l
  exact .inr ⟨e,f⟩

theorem Exact.two (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g) :
    ∃ i j, i ∈ usesAt F g ∧ j ∈ usesAt F g ∧ i ≠ j ∧ Split T i j g ∧
      (∀ k ∈ usesAt F g, k = i ∨ k = j) ∧ weightAt F g = 2 := by
  have u : weightAt F g = (usesAt F g).length := by
    simp [weightAt,retained,Lens.offStage e]
  have y : ∃ i j, i ∈ usesAt F g ∧ j ∈ usesAt F g ∧ i ≠ j := by
    have z : 1 < (usesAt F g).length := by omega
    have d : (usesAt F g).Nodup := (show positions.Nodup by decide).filter _
    generalize usesAt F g = L at d z ⊢
    match L with
    | [] => simp at z
    | [_] => simp at z
    | a::b::L =>
      exact ⟨a,b,by simp,by simp,fun h => (List.nodup_cons.mp d).1 (by rw [h];simp)⟩
  have pick : ∃ i j, i ∈ usesAt F g ∧ j ∈ usesAt F g ∧ i ≠ j ∧ Split T i j g := by
    obtain ⟨i,j,l,h,d⟩ := y
    rcases q.orient m l h d with v|v
    · exact ⟨i,j,l,h,d,v⟩
    exact ⟨j,i,h,l,d.symm,v⟩
  obtain ⟨i,j,l,h,d,v⟩ := pick
  have a (i) (t : rest i (val g) = T) (z : seeAt i (val g) = val g) : False :=
    q.nz (by rw [←t,rest,z];simp)
  have z (k) (b : k ∈ usesAt F g) : k = i ∨ k = j := by
    by_cases w : k = i
    · exact .inl w
    by_cases n : k = j
    · exact .inr n
    have f := (q.orient m b l w).resolve_left (fun c => a _ v.1 c.2)
    have o := (q.orient m b h n).resolve_right (fun c => a _ c.1 v.2)
    exact (a _ o.1 f.2).elim
  have bound : (usesAt F g).length ≤ 2 :=
    subLen ((show positions.Nodup by decide).filter _) (ys:=[i,j]) (fun k w => by simpa using z k w)
  exact ⟨i,j,l,h,d,v,z,by omega⟩

theorem Exact.parts (q : Exact F T r) (m : g ∈ F) (u : i ∈ usesAt F g)
    (e : rest i (val g) = T) :
    (rest i g.1 = T ∧ rest i g.2 = 0) ∨ (rest i g.1 = 0 ∧ rest i g.2 = T) := by
  obtain ⟨s,v⟩ := List.mem_filter.mp u
  obtain ⟨l,w⟩ := q.valid.closed _ m _ s (Bool.and_eq_true_iff.mp v).1
  obtain ⟨l1,w1⟩ := parents q.valid m
  rw [val,restXor] at e
  by_cases a : g.1 ∈ stage F
  · by_cases b : g.2 ∈ stage F
    · rcases splitStage q.valid s a with y|y
      · exact .inr ⟨y,by rw [y] at e;simpa using e⟩
      rcases splitStage q.valid s b with z|z
      · exact .inl ⟨by rw [z] at e;simpa using e,z⟩
      rw [y,z] at e
      exact (nonstage u (by rw [show val g = T from e];exact q.base)).elim
    rcases q.narrow _ s trivial _ w1 w b with h|h
    · exact .inl ⟨by rw [h] at e;simpa using e,h⟩
    exact .inr ⟨by bv_decide,h⟩
  rcases q.narrow _ s trivial _ l1 l a with h|h
  · exact .inr ⟨h,by rw [h] at e;simpa using e⟩
  exact .inl ⟨h,by bv_decide⟩

#print axioms Exact.two

end
end MC.Cut.Strip.Flow
