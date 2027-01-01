import KeyChi
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}

open TwoHoles (axes in12 sumsContains)
open MC.Innovations (sums)
variable {K : Mask} {t : Nat}

def odd2 (x : Mask) := TwoGap.Shear.parity (nib 2 x)
def heated (g : Gate) := incoming g && (edge g &&& in12 != 0)
def evenHot (g : Gate) := heated g && !odd2 (val g)

theorem odd2Xor (x y : Mask) : odd2 (x ^^^ y) = (odd2 x ^^ odd2 y) := by
  unfold odd2
  rw [nibXor]
  unfold TwoGap.Shear.parity
  bv_decide

theorem odd2Cut (x : Mask) : odd2 (cut12 x) = odd2 x := by
  unfold odd2 cut12 nib in12 stripe TwoGap.Shear.parity
  bv_decide

theorem odd2Visible : ((outputs.filter (fun x => !quiet x)).filter odd2).length = 0 := by
  native_decide

theorem chiOddVisible (mt : t ∈ axes 1) :
    ((outputs.filter (fun x => !quiet x)).filter (fun x => chi t x ^^ odd2 x)).length = 1 :=
  (show ∀ t ∈ axes 1, ((outputs.filter (fun x => !quiet x)).filter
    (fun x => chi t x ^^ odd2 x)).length = 1 by native_decide) _ mt

private theorem countEven (W : Word) (c : Mask → Bool) :
    2 * ((W.filter (fun x => !odd2 x)).filter c).length + (W.filter odd2).length =
      (W.filter c).length + (W.filter (fun x => c x ^^ odd2 x)).length := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    cases e : odd2 x <;> cases v : c x <;>
      simp only [List.filter_cons,e,v,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_true,if_false,Bool.false_xor,Bool.true_xor,List.length_cons] <;> omega

private theorem trueReader {A : Word} (f : Mask → Bool) (z : f 0 = false)
    (add : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) (m : x ∈ sums (A.map cut12)) (a : f x) :
    ∃ y ∈ A, f (cut12 y) := by
  induction A generalizing x with
  | nil =>
    have e : x = 0 := List.mem_singleton.mp m
    rw [e,z] at a
    contradiction
  | cons b A ih =>
    by_cases h : f (cut12 b)
    · exact ⟨b,List.mem_cons_self,h⟩
    suffices ∃ y ∈ A, f (cut12 y) by
      obtain ⟨y,w,k⟩ := this
      exact ⟨y,List.mem_cons_of_mem _ w,k⟩
    rcases List.mem_append.mp m with j|j
    · exact ih j a
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
    rw [add] at a
    exact ih k (by simpa [h] using a)


private theorem evenReader (W : Word) (one : (W.filter odd2).length = 1)
    (m : cut12 x ∈ sums (W.map cut12)) (e : odd2 x = false)
    (f : Mask → Bool) (z : f 0 = false) (add : ∀ x y, f (x ^^^ y) = (f x ^^ f y))
    (cut : ∀ x, f (cut12 x) = f x) (u : f x) :
    ∃ y ∈ W.filter (fun y => !odd2 y), f y := by
  obtain ⟨a,k⟩ := List.length_eq_one_iff.mp one
  obtain ⟨y,j,b⟩ := trueReader (fun v => f v ^^ (f a && odd2 v))
    (by dsimp only;rw [z];simp [odd2,TwoGap.Shear.parity,nib])
    (by intro p q;dsimp only;rw [odd2Xor,add];bv_decide)
    m (by dsimp only;rw [odd2Cut,e,cut,u];simp)
  rw [odd2Cut,cut] at b
  have v : ¬odd2 y := by
    intro d
    have t : y ∈ W.filter odd2 := List.mem_filter.mpr ⟨j,d⟩
    rw [k] at t
    rw [d,List.mem_singleton.mp t] at b
    simp at b
  exact ⟨y,List.mem_filter.mpr ⟨j,by simp [v]⟩,by simpa [v] using b⟩

theorem oddTriples (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (one : ((keyReads F K).filter odd2).length = 1)
    (n : ∀ t ∈ axes 1, ((keyReads F K).filter (chi t)).length ≤ 2)
    (r : ∀ t ∈ axes 1, ((keyReads F K).filter (fun x => chi t x ^^ odd2 x)).length ≤ 2)
    (t : Nat) (mt : t ∈ axes 1) :
    ∃ x ∈ wires F, key x = K ∧ nib 1 x = nib 1 (row t) := by
  let W := (keyReads F K).filter (fun x => !odd2 x)
  have m := chiRowSpan p h mt
  have e : odd2 (row t) = false :=
    (show ∀ i ∈ axes 1, odd2 (row i) = false by native_decide) _ mt
  obtain ⟨x,w,b⟩ := evenReader _ one m e (chi t) (by simp [chi]) (chiXor t) (chiCut mt)
    (by rw [chiRow mt mt];simp)
  have uniq {i : Nat} (mi : i ∈ axes 1) {u v : Mask} (j : u ∈ W)
      (a : chi i u) (k : v ∈ W) (c : chi i v) : u = v := by
    have eq : 2 * (W.filter (chi i)).length + _ = _ := countEven (keyReads F K) (chi i)
    have := n i mi
    have := r i mi
    have l : u ∈ W.filter (chi i) := List.mem_filter.mpr ⟨j,a⟩
    have r : v ∈ W.filter (chi i) := List.mem_filter.mpr ⟨k,c⟩
    have := List.length_pos_of_mem l
    obtain ⟨z,d⟩ := List.length_eq_one_iff.mp (show (W.filter (chi i)).length = 1 by omega)
    rw [d] at l r
    exact (List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm
  have patch (i : Nat) (mi : i ∈ axes 1) : chi i x = chi i (row t) := by
    rw [chiRow mi mt]
    by_cases e' : i = t
    · simp [e',b]
    rw [beq_eq_false_iff_ne.mpr e']
    apply Bool.eq_false_iff.mpr
    intro v
    obtain ⟨y,j,a⟩ := evenReader _ one m e (fun z => chi i z ^^ chi t z) (by simp [chi])
      (by intro y z; dsimp only;rw [chiXor,chiXor];bv_decide)
      (by intro z; dsimp only;rw [chiCut mi,chiCut mt])
      (by dsimp only;rw [chiRow mi mt,chiRow mt mt,beq_eq_false_iff_ne.mpr e'];simp)
    by_cases c : chi i y
    · rw [uniq mi j c w v,v,b] at a
      contradiction
    have d : chi t y := by simpa [c] using a
    exact c ((uniq mt j d w b).symm ▸ v)
  obtain ⟨a,d⟩ := chiReadWire p (List.mem_filter.mp w).1
  refine ⟨x,a,d,?_⟩
  have r := patch 1 (by decide)
  have u := patch 9 (by decide)
  have v := patch 17 (by decide)
  have z := patch 25 (by decide)
  unfold chi at r u v z
  unfold nib
  bv_decide

private theorem evenSource (wf : wellFormed F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (z : ∀ x ∈ keyReads F K, odd2 x = false)
    (m : x ∈ wires F) (q : ¬quiet x) (e : odd2 x = false ∨ key x ≠ K) :
    odd2 x = false ∧ cut12 x ∈ sums ((F.filter evenHot).map (fun g => cut12 (val g))) := by
  let S := sums ((F.filter evenHot).map (fun g => cut12 (val g)))
  let P (x : Mask) := ¬quiet x → (odd2 x = false ∨ key x ≠ K) → odd2 x = false ∧ cut12 x ∈ S
  suffices P x from this q e
  apply ancestors (P := P) wf _ _ m
  · intro y j _ n _
    have tab : inputs.all (fun x => quiet x || (!odd2 x && cut12 x == 0)) := by native_decide
    have d := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp tab _ j)).resolve_left n
    obtain ⟨a,c⟩ := Bool.and_eq_true_iff.mp d
    rw [beq_iff_eq.mp c]
    exact ⟨by simpa using a, Innovations.zero _⟩
  intro g j l r v u
  by_cases b : incoming g
  · by_cases d : edge g &&& in12 = 0
    · obtain ⟨a,b',c⟩ := edgeData b
      have ih : P (tail g) := by unfold tail;split <;> assumption
      have t : cut12 (val g) = cut12 (tail g) := by
        rw [←b'] at d
        unfold cut12
        bv_decide
      have o : odd2 (val g) = odd2 (tail g) := by
        rw [←odd2Cut (val g),t,odd2Cut]
      rw [o,a] at u
      rw [o,t]
      exact ih c u
    have ee := u.resolve_right (fun n => n (h _ (List.mem_filter.mpr ⟨j,b⟩) d))
    have t : g ∈ F.filter evenHot :=
      List.mem_filter.mpr ⟨j,Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨b,bne_iff_ne.mpr d⟩,by simp [ee]⟩⟩
    exact ⟨ee,sumsContains (List.mem_map_of_mem (f:=fun g => cut12 (val g)) t)⟩
  have v1 : ¬quiet g.1 := by intro t;exact b (by simp [incoming,v,t])
  have v2 : ¬quiet g.2 := by intro t;exact b (by simp [incoming,v,t])
  have ch : charged g := by simp [charged,v,b]
  have usePort (w : readsK K g) : odd2 (portK K g) = false :=
    z _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨j,w⟩)))
  have s1 : odd2 g.1 = false ∨ key g.1 ≠ K := by
    by_cases f : key g.1 = K
    · have a := usePort (by simp [readsK,ch,f])
      rw [portK,if_pos f] at a
      exact .inl a
    exact .inr f
  have s2 : odd2 g.2 = false ∨ key g.2 ≠ K := by
    by_cases f : key g.2 = K
    · have a := usePort (by simp [readsK,ch,f])
      have d : key g.1 ≠ K := by
        intro n
        apply v
        apply (keyZero _).mpr
        rw [val,keyAdd,n,f,BitVec.xor_self]
        rfl
      rw [portK,if_neg d] at a
      exact .inl a
    exact .inr f
  obtain ⟨a,c⟩ := l v1 s1
  obtain ⟨d,f⟩ := r v2 s2
  have add : cut12 (val g) = cut12 g.1 ^^^ cut12 g.2 := by unfold cut12 val;bv_decide
  rw [add,val,odd2Xor,a,d]
  exact ⟨rfl,Innovations.add c f⟩

/-- If all K reads are even, a fresh independent read direction must be
introduced at an even-valued entry on the two stripes. -/
theorem evenHotSeven (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (z : ∀ x ∈ keyReads F K, odd2 x = false) :
    7 ≤ (F.filter evenHot).length := by
  rw [←List.length_map (f := fun g => cut12 (val g))]
  apply fanRank p h
  intro x m
  obtain ⟨a,b⟩ := chiReadWire p m
  have q : ¬quiet x := fun u => fanNotZero p h (b.symm.trans ((keyZero _).mp u))
  exact (evenSource p.1 h z a q (.inl (z _ m))).2

theorem evenBase (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (z : ∀ x ∈ keyReads F K, odd2 x = false) (m : x ∈ base F) :
    odd2 x = false := by
  rcases List.mem_append.mp m with t|t
  · obtain ⟨g,w,rfl⟩ := List.mem_map.mp t
    obtain ⟨j,c⟩ := List.mem_filter.mp w
    have v : ¬quiet (val g) := by simpa using (Bool.and_eq_true_iff.mp c).1
    have b : ¬incoming g := by simpa using (Bool.and_eq_true_iff.mp c).2
    have parents {G : List Gate} (f : wellFormed G) (u : g ∈ G) : g.1 ∈ wires G ∧ g.2 ∈ wires G := by
      induction G with
      | nil => contradiction
      | cons a G ih =>
        obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp f
        rw [wires_cons]
        rcases List.mem_cons.mp u with rfl|k
        · exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩
        exact ⟨List.mem_cons_of_mem _ (ih s k).1,List.mem_cons_of_mem _ (ih s k).2⟩
    obtain ⟨l,r⟩ := parents p.1 j
    by_cases d : key (val g) = K
    · have q : ¬quiet g.1 ∧ ¬quiet g.2 := by simpa [incoming,v] using b
      have n1 : key g.1 ≠ K := by
        intro e
        apply q.2
        apply (keyZero _).mpr
        rw [val,keyAdd,e] at d
        bv_decide
      have n2 : key g.2 ≠ K := by
        intro e
        apply q.1
        apply (keyZero _).mpr
        rw [val,keyAdd,e] at d
        bv_decide
      rw [val,odd2Xor,(evenSource p.1 h z l q.1 (.inr n1)).1,
        (evenSource p.1 h z r q.2 (.inr n2)).1]
      rfl
    exact (evenSource p.1 h z (List.mem_append_left _ (List.mem_map_of_mem j)) v (.inr d)).1
  obtain ⟨a,b⟩ := List.mem_filter.mp t
  have tab : inputs.all (fun y => quiet y || !odd2 y) := by native_decide
  simpa using ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp tab _ a)).resolve_left
    (by simpa using b))
end MC.Cut.Strip.Fold.Triad.Exterior
