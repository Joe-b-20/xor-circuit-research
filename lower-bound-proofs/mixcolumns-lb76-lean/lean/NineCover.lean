import NineRates
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 4200000
noncomputable section
open Classical
variable {gs : List Gate} {U : Word} {h j : Mask}

theorem trim9 (c : Nine gs) (m : h ∈ helpers false gs) (n : j ∈ helpers false gs)
    (ne : h ≠ j) (d : U.Nodup) (s : U ⊆ missLinks false gs h) :
    ∃ V : Word, V.Nodup ∧ V ⊆ U ∧ (∀ x ∈ V, x ∉ missLinks false gs j) ∧ U.length ≤ V.length+1 := by
  let f := fun x => decide (x ∈ missLinks false gs j)
  have k : (U.filter f).length ≤ 1 := by
    have e := d.filter f
    have i (x) (a : x ∈ U.filter f) : Touch gs (core false) h x ∧ Touch gs (core false) j x :=
      ⟨(linkMem.mp (s (List.mem_filter.mp a).1)).2,
       (linkMem.mp (of_decide_eq_true (List.mem_filter.mp a).2 : x ∈ missLinks false gs j)).2⟩
    generalize U.filter f = Q at i e ⊢
    match Q with
    | [] | [_] => simp
    | x::y::_ =>
      obtain ⟨a,b⟩ := i x (by simp)
      obtain ⟨u,v⟩ := i y (by simp)
      have t := oneCommon c.ok.1 c.fr (helperOk m).1 (helperOk n).1 ne (helperOk m).2 a u b v
      exact False.elim ((List.nodup_cons.mp e).1 (by simp [t]))
  have l := Five.splitLength U f
  exact ⟨_,d.filter (fun x => !f x),fun _ i => (List.mem_filter.mp i).1,
    fun _ i => by simpa [f] using (List.mem_filter.mp i).2,by omega⟩

variable {i k x y : Mask}
abbrev B (gs : List Gate) (h : Mask) := missLinks false gs h
def Box (gs : List Gate) (h : Mask) :=
  h ∈ helpers false gs ∧ rCount false gs h = 0 ∧ (B gs h).length = 4

theorem boxes (c : Nine gs) : ∃ i j k, Box gs i ∧ Box gs j ∧ Box gs k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have v := (tight c (graph c)).2.2.2.2.2.1
  have d : (quads gs (helpers false gs)).Nodup := ((ndOdd c.fr).filter _).filter _
  have a (x) (m : x ∈ quads gs (helpers false gs)) : Box gs x :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  unfold quadN at v
  generalize quads gs (helpers false gs) = Q at d a v
  match Q with
  | [] | [_] | [_,_] => contradiction
  | x::y::z::_ =>
    exact ⟨x,y,z,a _ (by simp),a _ (by simp),a _ (by simp),by simp at d;grind⟩

theorem disjoint9 (c : Nine gs) (a : Box gs i) (b : Box gs j) (ij : i ≠ j)
    (d : U.Nodup) (s : U ⊆ absent false gs)
    (di : ∀ x ∈ U, x ∉ B gs i) (dj : ∀ x ∈ U, x ∉ B gs j) : U.length ≤ 2 := by
  have nd (x) : (B gs x).Nodup := ((evenND c.fr).filter _).filter _
  obtain ⟨V,n,v,o,l⟩ := trim9 c b.1 a.1 (Ne.symm ij) (nd j) (List.Subset.refl _)
  have r : (B gs i ++ (V ++ U)).Nodup := by
    refine List.nodup_append.mpr ⟨nd i,List.nodup_append.mpr ⟨n,d,?_⟩,?_⟩
    · intro x mx y my e;subst y;exact dj _ my (v mx)
    intro x mx y my e;subst y
    exact (List.mem_append.mp my).elim (fun p => o _ p mx) (fun p => di _ p mx)
  have m : B gs i ++ (V ++ U) ⊆ absent false gs := by
    intro x mx
    rcases List.mem_append.mp mx with p|p
    · exact (linkMem.mp p).1
    exact (List.mem_append.mp p).elim (fun t => (linkMem.mp (v t)).1) (fun t => s t)
  have t := subLen r m
  have q : (absent false gs).length = 9 := c.q
  simp only [List.length_append,a.2.2] at t
  have := b.2.2
  omega

theorem unique9 (c : Nine gs) (m : i ∈ helpers false gs) (n : j ∈ helpers false gs)
    (ne : i ≠ j) (u : x ∈ B gs i) (v : x ∈ B gs j) (w : y ∈ B gs i) (t : y ∈ B gs j) : x = y :=
  oneCommon c.ok.1 c.fr (helperOk m).1 (helperOk n).1 ne (helperOk m).2
    (linkMem.mp u).2 (linkMem.mp w).2 (linkMem.mp v).2 (linkMem.mp t).2

structure Cover9 (gs : List Gate) (i j k x : Mask) (W : Word) : Prop where
  left : x ∈ B gs i
  right : x ∈ B gs j
  third : x ∉ B gs k
  list : W.Nodup
  two : W.length = 2
  inThird : W ⊆ B gs k
  outL : ∀ y ∈ W, y ∉ B gs i
  outR : ∀ y ∈ W, y ∉ B gs j
  cover : ∀ y ∈ absent false gs, y ∈ B gs i ∨ y ∈ B gs j ∨ y ∈ W

theorem cover9 (c : Nine gs) (a : Box gs i) (b : Box gs j) (e : Box gs k)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : ∃ x W, Cover9 gs i j k x W := by
  have nd (x) : (B gs x).Nodup := ((evenND c.fr).filter _).filter _
  obtain ⟨V,d,v,l,o⟩ := trim9 c e.1 a.1 (Ne.symm ik) (nd k) (List.Subset.refl _)
  obtain ⟨W,n,w,r,p⟩ := trim9 c e.1 b.1 (Ne.symm jk) d v
  have s : W ⊆ absent false gs := fun _ m => (linkMem.mp (v (w m))).1
  have t (x) (m : x ∈ W) := l x (w m)
  have h := disjoint9 c a b ij n s t r
  have z := e.2.2
  have two : W.length = 2 := by omega
  have all (y) (my : y ∈ absent false gs) : y ∈ B gs i ∨ y ∈ B gs j ∨ y ∈ W := by
    by_cases u : y ∈ B gs i
    · exact .inl u
    by_cases f : y ∈ B gs j
    · exact .inr (.inl f)
    refine .inr (.inr (Classical.byContradiction fun no => ?_))
    have := disjoint9 c a b ij (List.nodup_cons.mpr ⟨no,n⟩) (List.cons_subset.mpr ⟨my,s⟩)
      (by intro x m;rcases List.mem_cons.mp m with rfl|m;exact u;exact t _ m)
      (by intro x m;rcases List.mem_cons.mp m with rfl|m;exact f;exact r _ m)
    rw [List.length_cons,two] at this;contradiction
  have meet : ∃ x ∈ B gs i, x ∈ B gs j := by
    apply Classical.byContradiction
    intro no
    have d : (B gs i ++ (B gs j ++ W)).Nodup := by
      refine List.nodup_append.mpr ⟨nd i,List.nodup_append.mpr ⟨nd j,n,?_⟩,?_⟩
      · intro x mx y my h;subst y;exact r _ my mx
      intro x mx y my h;subst y
      exact (List.mem_append.mp my).elim (fun p => no ⟨_,mx,p⟩) (fun p => t _ p mx)
    have u : B gs i ++ (B gs j ++ W) ⊆ absent false gs := by
      intro x mx
      rcases List.mem_append.mp mx with p|p
      · exact (linkMem.mp p).1
      exact (List.mem_append.mp p).elim (fun t => (linkMem.mp t).1) (fun t => s t)
    have y := subLen d u
    have q : (absent false gs).length = 9 := c.q
    simp only [List.length_append,a.2.2,b.2.2,two,q] at y
    contradiction
  obtain ⟨x,i₀,j₀⟩ := meet
  refine ⟨x,W,i₀,j₀,?_,n,two,fun _ m => v (w m),t,r,all⟩
  intro m
  have k₀ : B gs k ⊆ x::W := by
    intro y u
    rcases all _ (linkMem.mp u).1 with o|o|o
    · exact List.mem_cons.mpr (.inl (unique9 c a.1 e.1 ik o u i₀ m))
    · exact List.mem_cons.mpr (.inl (unique9 c b.1 e.1 jk o u j₀ m))
    exact List.mem_cons_of_mem _ o
  have := subLen (nd k) k₀
  rw [List.length_cons,two,z] at this
  contradiction
end
#print axioms MC.Rim.cover9
end MC.Rim
