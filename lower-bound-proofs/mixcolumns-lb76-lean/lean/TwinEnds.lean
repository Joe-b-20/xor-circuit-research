import OpposingBands
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
def uses (F : List Gate) (i : Nat) (x : Mask) := Core.reaches F (Core.singleBlock i) x
def frontier (F : List Gate) (i j : Nat) (x : Mask) :=
  uses F i x ∧ uses F j x ∧ x ∉ stage F ∧ erase j x ≠ x
def tipAt (F : List Gate) (i j : Nat) (g : Gate) :=
  frontier F i j (val g) ∧ ¬∃ k ∈ F, frontier F i j (val k) ∧ Child g k
def ends (F : List Gate) (i j : Nat) := F.filter fun g => decide (tipAt F i j g)

theorem district (p : Valid F) (ij : Triple.Pair i j) (b : Band F i j X) :
    District F i j := by
  refine ⟨p,b.pos,fun _ h => ?_,?_⟩
  · rw [b.imports _ h];exact b.lane
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide

theorem frontier.split (h : frontier F i j x) (ij : Triple.Pair i j) :
    splitAtMask F i j x := by
  obtain ⟨⟨a,b,c,d⟩,⟨u,v,w,e⟩,s,y⟩ := h
  have ne : j ≠ i := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  exact ⟨⟨s,⟨a,b,beq_iff_eq.mp c,decide_eq_true (.inl d)⟩,
    u,v,fun t => ne ((beq_iff_eq.mp w).symm.trans t),decide_eq_true (.inl e)⟩,y⟩

theorem start (ij : Triple.Pair i j) (q : District F i j) (m : g ∈ F) (c : frontier F i j (val g))
    (n : g ∉ (arrivals F i).map Prod.snd) :
    ∃ h ∈ F, frontier F i j (val h) ∧ Child h g := by
  obtain ⟨h,a,d,l⟩ := q.start m (c.split ij) n
  have f {r} (u : uses F r (val g)) : uses F r (val h) := by
    obtain ⟨u,v⟩ := Core.follow m u
    rcases l with e|e <;> rw [e] <;> assumption
  exact ⟨h,a,⟨f c.1,f c.2.1,d.1.1,d.2⟩,l⟩

theorem last (ij : Triple.Pair i j) (q : District F i j) (b : ¬Forked F i)
    (m : h ∈ F) (w : frontier F i j (val h))
    (u : g ∈ F) (e : uses F i (val g)) (l : Child h g)
    (n : ¬frontier F i j (val g)) : h ∈ ends F i j := by
  apply List.mem_filter.mpr
  refine ⟨m,decide_eq_true ⟨w,?_⟩⟩
  rintro ⟨k,y,d,v⟩
  obtain ⟨j',z,c⟩ := q.locate y (d.split ij).1
  obtain ⟨t,t1,t2,t3⟩ := e
  have ns : val g ∉ stage F := by
    intro s
    obtain ⟨a,b⟩ := (stageInfo q.ok.fr).2.2.2.1 _ u s
    apply w.2.2.1
    rcases l with e|e <;> rw [e] <;> assumption
  have a := charged (g:=g) t1 (decide_eq_true (.inl t3)) ns
  have x := (blockPlace F (val g) t).trans (beq_iff_eq.mp t2)
  exact n ((q.unique b m (w.split ij) u a x l y z c v).symm ▸ d)
theorem small (ij : Triple.Pair r t) (q : District F r t) (b : ¬Forked F r) :
    (ends F r t).length ≤ (arrivals F r).length := by
  let S := F.filter fun g => decide (frontier F r t (val g))
  let A := (arrivals F r).map Prod.snd
  let M := S.filter fun g => decide (g ∉ A)
  let L := S.filter fun g => decide (g ∈ A)
  have nd : S.Nodup := (gatesND q.ok.fr).filter _
  have desc (g) (m : g ∈ S) : g ∈ F ∧ frontier F r t (val g) :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have ex (g) : ∃ h, g ∈ M → h ∈ S ∧ Child h g := by
    by_cases m : g ∈ M
    · obtain ⟨v,e⟩ := List.mem_filter.mp m
      obtain ⟨y,z⟩ := desc _ v
      obtain ⟨h,a,k,l⟩ := start ij q y z (of_decide_eq_true e)
      exact ⟨_,fun _ => ⟨List.mem_filter.mpr ⟨a,decide_eq_true k⟩,l⟩⟩
    exact ⟨g,fun u => (m u).elim⟩
  let f := fun g => Classical.choose (ex g)
  have spec (g) (u : g ∈ M) : f g ∈ S ∧ Child (f g) g :=
    Classical.choose_spec (ex g) u
  have free : (M.map f ++ ends F r t).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND (nd.filter _) ?_,(gatesND q.ok.fr).filter _,?_⟩
    · intro g m k n e
      obtain ⟨a,c⟩ := desc _ (spec g m).1
      obtain ⟨u,v⟩ := desc _ (List.mem_filter.mp m).1
      obtain ⟨w,z⟩ := desc _ (List.mem_filter.mp n).1
      obtain ⟨i,s,d⟩ := q.locate u (v.split ij).1
      obtain ⟨j,l,y⟩ := q.locate w (z.split ij).1
      exact q.unique b a (c.split ij) u s d (spec g m).2 w l y (e.symm ▸ (spec k n).2)
    intro h m k n a
    subst k
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,z⟩ := desc _ (List.mem_filter.mp u).1
    exact (of_decide_eq_true (List.mem_filter.mp n).2).2 ⟨g,v,z,(spec g u).2⟩
  have l : M.map f ++ ends F r t ⊆ S := by
    intro h n
    rcases List.mem_append.mp n with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      exact (spec g u).1
    obtain ⟨a,k⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨a,decide_eq_true (of_decide_eq_true k).1⟩
  have a := subLen free l
  rw [List.length_append,List.length_map] at a
  have z := subLen (show L.Nodup from nd.filter _) (show L ⊆ A from
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have length : M.length + L.length = S.length := by
    unfold M L;generalize S = G
    induction G with
    | nil => rfl
    | cons g G ih => by_cases k : g ∈ A <;> simp [k] at ih ⊢ <;> omega
  unfold A at z;rw [List.length_map] at z
  omega
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
