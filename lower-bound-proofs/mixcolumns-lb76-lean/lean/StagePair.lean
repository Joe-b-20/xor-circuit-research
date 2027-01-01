import JointView
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

def avoid (z : Mask) (g : Gate) := val g != z

theorem avoidRun {I K : Word} (j : I ⊆ K) (v : z ∈ K) (w : containsAll I L) :
    containsAll K (L.filter (avoid z)) ∧
    L.map val ++ I ⊆ (L.filter (avoid z)).map val ++ K := by
  have a : containsAll K (L.map id) := by simpa using Bundle.monoRun w j
  have h := reuseList id (avoid z) a (by
    intro g _ n
    have e : val g = z := by simpa [avoid] using n
    exact e.symm ▸ v)
  simp only [List.map_id] at h
  exact ⟨h.1,fun _ m => h.2 (List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun q => j q)))⟩

theorem newSource (p : Least F) (a : x ∈ stage F) (b : y ∈ stage F)
    (u : Pure (x ^^^ y)) (m : x ^^^ y ∈ wires F) (n : x ^^^ y ∉ stage F) :
    ∃ G, Valid G ∧ G.length = F.length ∧ stage F ⊆ stage G ∧ x ^^^ y ∈ stage G ∧
      (remnant F whole).filter (avoid (x ^^^ y)) ⊆ G := by
  let z := x ^^^ y
  let A := remnant F whole
  let H := outside F whole
  let J := (x,y)::H
  let K := J.map val ++ (0::inputs)
  let R := A.filter (avoid z)
  let G := R ++ J
  have q : Minimum F := ⟨p.valid.ok,p.shortest⟩
  obtain ⟨w,t⟩ := (residualExact q whole).1
  obtain ⟨s,h,_⟩ := outsideOK p.valid whole
  have j : containsAll (0::inputs) J := ⟨h (List.mem_cons_of_mem _ a),h (List.mem_cons_of_mem _ b),s⟩
  have f : free F whole ⊆ K := fun _ d => List.mem_cons_of_mem z d
  have v : z ∈ K := List.mem_cons_self
  obtain ⟨r,d⟩ := avoidRun f v w
  have run : containsAll (0::inputs) G := ready j r
  have goals : outputs ⊆ G.map val ++ (0::inputs) := by
    intro x e
    obtain ⟨i,l,c⟩ := List.mem_flatMap.mp (outputCover e)
    rw [show G = R ++ J from rfl,List.map_append,List.append_assoc]
    exact d (t i l rfl c)
  have pos : R.length < A.length := by
    obtain ⟨g,m,e⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
      (fun k => n ((stageInfo p.valid.fr).1 k)))
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨g,List.mem_filter.mpr ⟨m,?_⟩,by simp [avoid,e,z]⟩
    simp [wanted,whole,reaches,e,n]
  have len : G.length ≤ F.length := by
    have tr : A.length + H.length = F.length := splitLength F whole
    rw [show G = R ++ (x,y)::H from rfl,List.length_append,List.length_cons];omega
  obtain ⟨T,c,t,d,o⟩ := assembleSub run goals
  have y := p.shortest T c
  have e : T = G := o.eq_of_length (by omega)
  subst T
  have vg : Valid G := ⟨c,t⟩
  have st : stage F ⊆ stage G := by
    apply stageMono p.valid vg
    intro g m u
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨m,decide_eq_true (.inl u)⟩)))
  exact ⟨G,vg,by omega,st,keepAll (g:=(x,_)) (List.mem_append.mpr (.inr List.mem_cons_self))
    (st a) (st b) (Physical.pureSingle u) c.1 t,fun _ k => List.mem_append.mpr (.inl k)⟩

/-- The single-stripe stage of a minimum with least ancestry is
    closed under every pure two-term sum present anywhere in the circuit. -/
theorem stagePair (p : Least F) (a : x ∈ stage F) (b : y ∈ stage F)
    (u : Pure (x ^^^ y)) (m : x ^^^ y ∈ wires F) : x ^^^ y ∈ stage F := by
  apply Classical.byContradiction;intro n
  obtain ⟨G,v,l,inc,d,sub⟩ := newSource p a b u m n
  obtain ⟨g,t,e⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
    (fun k => n ((stageInfo p.valid.fr).1 k)))
  obtain ⟨r,h,f⟩ := (noWaste p t).resolve_left (fun k => n (e ▸ k))
  have le (i : Nat) : (cone G i).length ≤ ((cone F i).filter (avoid (x ^^^ y))).length := by
    have k : (0:Mask)::stage F ⊆ 0::stage G := List.cons_subset.mpr
      ⟨List.mem_cons_self,fun _ j => List.mem_cons_of_mem _ (inc j)⟩
    have q := coneOK p.valid i
    obtain ⟨s,z⟩ := avoidRun k (List.mem_cons_of_mem _ d) q.1
    apply cheapCone (F:=G) v _ (List.Subset.refl _) ⟨s,fun j r y _ m => z (q.2 j r y m)⟩
    intro h u
    obtain ⟨j,a⟩ := List.mem_filter.mp u
    obtain ⟨o,b⟩ := List.mem_filter.mp j
    have w := (of_decide_eq_true b).1
    exact sub (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨o,by simp [wanted,whole,reaches,w]⟩,a⟩)
  have lt : (cone G r).length < (cone F r).length :=
    Nat.lt_of_le_of_lt (le r) (List.length_filter_lt_length_iff_exists.mpr
      ⟨g,List.mem_filter.mpr ⟨t,f⟩,by simp [avoid,e]⟩)
  have sum (L : List Nat) : (L.map fun i => (cone G i).length).sum + (if r ∈ L then 1 else 0) ≤
      (L.map fun i => (cone F i).length).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      have k := Nat.le_trans (le i) (List.length_filter_le _ _)
      simp only [List.map_cons,List.sum_cons]
      by_cases j : r = i
      · subst i;rw [if_pos List.mem_cons_self];omega
      simp only [List.mem_cons,j,false_or];omega
  have q := sum blocks
  rw [if_pos h] at q
  have := p.narrow G v l
  unfold volume at this
  omega

theorem inputPair (p : Least F) (a : x ∈ inputs) (b : y ∈ inputs)
    (u : Pure (x ^^^ y)) (m : x ^^^ y ∈ wires F) : x ^^^ y ∈ stage F :=
  stagePair p ((stageInfo p.valid.fr).1 a) ((stageInfo p.valid.fr).1 b) u m

#print axioms stagePair
end
end MC.Cut.Strip.Fold.Triad.Core
