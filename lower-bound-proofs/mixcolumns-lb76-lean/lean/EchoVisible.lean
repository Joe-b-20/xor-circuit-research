import EchoBill
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

theorem visibleUp (v : seeAt j T = T) (l : region j i) : seeAt i T = T := by
  rcases l with rfl|⟨d,rfl⟩
  · exact v
  have h : Lens.window (i-1) &&& Lens.window i = Lens.window (i-1) := by
    have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
    rcases a with rfl|rfl <;> decide
  unfold seeAt at v ⊢;bv_decide

theorem unchanged (q : Exact F T r) (s : i ∈ positions) (v : seeAt i T = T)
    (l : x ∈ wires F) (u : usedAt F i x) (n : seeAt i x ≠ 0) :
    seeAt i x = x := by
  by_cases y : x ∈ stage F
  · exact Lens.intact s ((stageInfo q.valid.fr).2.2.1 _ y) n
  have a := q.narrow _ s trivial _ l u y
  have b := q.nz
  unfold EitherZero Flow.rest at a;unfold seeAt at a v ⊢;bv_decide

theorem rawRun (q : Exact F T r) (s : i ∈ positions) (v : seeAt i T = T) (H : List Gate) :
    ((model F H).run i).Sublist F := by
  let L := F.filter fun g => privateAt F i g && tax F H seeAt i g
  have ident : L.map (color seeAt i) = L.map id := by
    apply List.map_congr_left
    intro g w
    obtain ⟨m,b⟩ := List.mem_filter.mp w
    obtain ⟨n,t⟩ := Bool.and_eq_true_iff.mp b
    have u : i ∈ usesAt F g := List.mem_filter.mpr ⟨s,n⟩
    have l := allWires q.valid.ok.1 m
    obtain ⟨y,z⟩ := q.valid.closed _ m _ s (used u)
    simp only [tax,Bool.and_eq_true, bne_iff_ne] at t
    rw [color,unchanged q s v (l (by simp [eqn])) y t.1.1.1.2,
      unchanged q s v (l (by simp [eqn])) z t.1.1.2]
    rfl
  change (L.map (color seeAt i)).Sublist F
  rw [ident,List.map_id]
  exact List.filter_sublist

theorem original (q : Exact F T r) (v : seeAt j T = T) (H : List Gate) :
    jobs (model F H) j ⊆ F := by
  intro k y
  obtain ⟨i,s,c⟩ := List.mem_flatMap.mp y
  by_cases a : region j i
  · rw [if_pos a] at c
    exact (rawRun q s (visibleUp v a) H).subset c
  simp [a] at c

theorem fullRun (q : Exact F T r) (w : Prepared F T H)
    (m : g ∈ F) (e : 1 < weightAt F g) (u : i ∈ usesAt F g) (v : seeAt i T = T) :
    val g ∉ Bundle.supply (model F H) i ∧ val g ∈ ((model F H).run i).map val := by
  have s := (List.mem_filter.mp u).1
  obtain ⟨t,k,b⟩ := orient q m e
  have n := notPure q b w.pool.fr
  have l := modelStock q.valid w.pool s m u
  rw [fullValue q m e s (used u) v] at l
  suffices a : val g ∉ Bundle.supply (model F H) i from
    ⟨a,(List.mem_append.mp l).resolve_right a⟩
  intro a
  have c := (List.mem_append.mp ((List.mem_cons.mp a).resolve_left
    (Flow.nonzero q.valid u))).resolve_left n
  rw [Bundle.carry] at c;split at c
  next d =>
    obtain ⟨p,h,z⟩ := List.mem_map.mp ((List.mem_append.mp (List.mem_filter.mp c).1).resolve_right n)
    obtain ⟨l,y,rfl⟩ := List.mem_map.mp h
    obtain ⟨f,a⟩ := List.mem_filter.mp y
    have s' := (prevPlain d).2
    have o : i-1 ∈ usesAt F l := List.mem_filter.mpr ⟨s',(Bool.and_eq_true_iff.mp a).1⟩
    have eq : seeAt (i-1) (val l) = val g := by
      rw [←z];unfold seeAt color val;dsimp;bv_decide
    obtain ⟨x',v'⟩ := recoverParent q m e s' (used o) (tailVal (List.mem_map_of_mem f)) eq
    obtain rfl := sameGate q.valid.fr m f x'
    have := cleanOnly q b o v'
    have := cleanOnly q b u v
    have : i=1 ∨ i=4 := by simpa [dropHigh] using d
    omega
  contradiction

end
end MC.Cut.Strip.Echo
