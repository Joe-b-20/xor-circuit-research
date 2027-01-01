import FlowRegion
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

theorem twoOnly {P : Nat → Gate → Bool} (d : Lens.saving F P ≤ 2)
    (m : h ∈ F) (u : i ∈ usesAt F h) (a : ¬P i h)
    (n : k ∈ F) (v : j ∈ usesAt F k) (b : ¬P j k) (e : h ≠ k)
    (l : g ∈ F) (s : r ∈ usesAt F g) (c : ¬P r g) :
    (r,g) = (i,h) ∨ (r,g) = (j,k) := by
  apply Classical.byContradiction;intro z
  let M := (slots F).filter fun w => !(P w.1 w.2)
  have w : [(r,g),(i,h),(j,k)] ⊆ M := by
    intro x y
    simp only [List.mem_cons,List.not_mem_nil,or_false] at y
    rcases y with rfl|rfl|rfl
    · exact List.mem_filter.mpr ⟨slot l s,by simpa using c⟩
    · exact List.mem_filter.mpr ⟨slot m u,by simpa using a⟩
    exact List.mem_filter.mpr ⟨slot n v,by simpa using b⟩
  have nd : [(r,g),(i,h),(j,k)].Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨fun a => z (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using a),?_⟩
    exact List.nodup_cons.mpr ⟨fun a => e (congrArg Prod.snd (List.mem_singleton.mp a)),by simp⟩
  have b : 3 ≤ Lens.saving F P := subLen nd (ys:=M) (fun _ x => w x)
  omega

def Child (h k : Gate) := val h = k.1 ∨ val h = k.2

theorem parents (p : Valid F) (m : g ∈ F) : g.1 ∈ wires F ∧ g.2 ∈ wires F :=
  ⟨allWires p.ok.1 m (by simp [eqn] : g.1 ∈ eqn g),allWires p.ok.1 m (by simp [eqn] : g.2 ∈ eqn g)⟩

theorem before (p : Valid F) (m : k ∈ F) :
    ∃ I : Word, Sealed I F ∧ k.1 ∈ I ∧ k.2 ∈ I ∧ val k ∉ I := by
  have aux : ∀ S : List Gate, S ⊆ F → wellFormed S → Fresh S → k ∈ S →
      ∃ I : Word, Sealed I F ∧ k.1 ∈ I ∧ k.2 ∈ I ∧ val k ∉ I := by
    intro S
    induction S with
    | nil => simp
    | cons g S ih =>
      intro sub w f b
      have t := (List.cons_subset.mp sub).2
      obtain ⟨⟨l,r⟩,u⟩ := wf_cons.mp w
      rcases List.mem_cons.mp b with rfl|n
      · refine ⟨wires S,?_,l,r,f.1⟩
        intro h a q
        have y : val h ∉ inputs := by
          intro e
          have z : ∀ G : List Gate, Fresh G → h ∈ G → False := by
            intro G
            induction G with
            | nil => simp
            | cons j G ih =>
              intro fr b
              rcases List.mem_cons.mp b with rfl|b
              · exact fr.1 (List.mem_append.mpr (.inr e))
              exact ih fr.2 b
          exact z _ p.fr a
        obtain ⟨j,b,c⟩ := List.mem_map.mp ((List.mem_append.mp q).resolve_right y)
        have eq := sameGate p.fr a (t b) c
        subst j
        exact ⟨allWires u b (by simp [eqn] : h.1 ∈ eqn h),allWires u b (by simp [eqn] : h.2 ∈ eqn h)⟩
      exact ih t u f.2 n
  exact aux F (List.Subset.refl _) p.ok.1 p.fr m

theorem irreflexive (p : Valid F) (m : h ∈ F) : ¬Child h h := by
  obtain ⟨_,_,l,r,n⟩ := before p m
  rintro (a|a) <;> apply n <;> rw [a] <;> assumption

theorem noCycle (p : Valid F) (m : h ∈ F) (n : k ∈ F) (w : Child h k) : ¬Child k h := by
  obtain ⟨I,s,l,r,d⟩ := before p n
  have y : val h ∈ I := by rcases w with w|w <;> rw [w] <;> assumption
  obtain ⟨b,c⟩ := s h m y
  rintro (a|a) <;> apply d <;> rw [a] <;> assumption

theorem nonzero (p : Valid F) (u : i ∈ usesAt F g) : val g ≠ 0 := by
  obtain ⟨j,s,⟨y,b,r⟩,_⟩ := placeOf u
  intro z
  have v : ∀ a ∈ positions, (0:Mask) ∉ primary (col a) := by native_decide
  obtain ⟨k,m,d,_⟩ := childPath r (fun e => v j s (by rwa [←z,e]))
  obtain ⟨l,q⟩ := nz p.ok.1 p.fr m
  rcases d with e|e
  · exact l (e.symm.trans z)
  exact q (e.symm.trans z)

theorem nextGate (p : Valid F) (m : h ∈ F) (u : i ∈ usesAt F h) (a : awayAt i t) (v : (val h).getLsbD t) :
    ∃ j g, g ∈ F ∧ j ∈ usesAt F g ∧ awayAt j t ∧
      (val h = g.1 ∨ val h = g.2) ∧ block j = block i ∧ h ≠ g := by
  have n := nonstage u
  obtain ⟨s,b⟩ := List.mem_filter.mp u
  have q := (Bool.and_eq_true_iff.mp b).1
  have act : ∃ k ∈ positions, path F k (val h) ∧ awayAt k t ∧ block k = block i := by
    rcases of_decide_eq_true q with c|⟨d,c,l⟩
    · exact ⟨i,s,c,a,rfl⟩
    have d1 : dropHigh (i+1) := by rcases d with rfl|rfl <;> decide
    have d2 : Lens.window (i+1) = Lens.window i ||| stripe (i+1) := by
      rcases d with rfl|rfl <;> decide
    have e := congrArg (fun z : Mask => z.getLsbD t) (boxOut d1 l n)
    have f : (stripe (i+1)).getLsbD t = false := by simpa [v] using e
    exact ⟨i+1,by rcases d with rfl|rfl <;> decide,c,by
      unfold awayAt at *;rw [d2,BitVec.getLsbD_or,a,f];rfl,by rcases d with rfl|rfl <;> decide⟩
  obtain ⟨k,d,⟨y,b,r⟩,a,eq⟩ := act
  have ne : val h ≠ y := by intro e;subst y;have := offTarget d a b;rw [v] at this;contradiction
  obtain ⟨g,l,z,u⟩ := childPath r ne
  have o : val g ∉ stage F := by
    intro e
    obtain ⟨w,t⟩ := (stageInfo p.fr).2.2.2.1 g l e
    rcases z with z|z <;> rw [z] at n <;> contradiction
  refine ⟨_,g,l,charged d (decide_eq_true (.inl ⟨y,b,u⟩)) o,moved a,z,(blockPlace _ _ _).trans eq,?_⟩
  exact fun e => irreflexive p m (by subst g;exact z)

end
end MC.Cut.Strip.Flow
