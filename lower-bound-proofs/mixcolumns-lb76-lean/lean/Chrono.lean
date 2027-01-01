import NibThree
import FreeContact
namespace MC.Cut.Strip.Fold.Triad.TwoGap.Chrono
open MC.Reverse MC.Bipolar Triple Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
noncomputable section
variable {S L K : List Nib} {a b c : Nib} {T : List (List Nib)}
variable {F G : List Gate} {i j : Nat} {x y : Mask}

def low (v : MC.Side.Val) : Nib := v.extractLsb' 0 4

/-- Labels paid for on the pure side can be used to generate mixed wires only
    through labels that occur in the contact set. -/
private def seeds (S L : List Nib) := L.filter fun n => decide (n ∈ S)
private def allowed (S L : List Nib) (a : Nib) :=
  a ∈ L ∨ a ∈ S ∧ a ∈ nibSums (seeds S L)
private def good (i j : Nat) (S L : List Nib) (x : Mask) :=
  (nib j x = 0 → allowed S L (nib i x)) ∧
  (nib j x ≠ 0 → nib i x ∈ nibSums (seeds S L))

private theorem seedMono (h : L ⊆ K) : nibSums (seeds S L) ⊆ nibSums (seeds S K) :=
  nibClosure fun _ m => nibIncl (List.filter_subset _ h m)

private theorem monotone (h : L ⊆ K) (v : allowed S L a) : allowed S K a :=
  v.imp (fun m => h m) (fun m => ⟨m.1,seedMono h m.2⟩)

private theorem goodMono (h : L ⊆ K) (v : good i j S L x) : good i j S K x :=
  ⟨fun z => monotone h (v.1 z),fun z => seedMono h (v.2 z)⟩

private theorem useSeed (m : allowed S L a) (d : a ∈ S ∨ a = 0) : a ∈ nibSums (seeds S L) := by
  rcases d with d|rfl
  · exact m.elim (fun p => nibIncl (List.mem_filter.mpr ⟨p,decide_eq_true d⟩)) And.right
  exact nibZero _

private def used (S L : List Nib) (T : List (List Nib)) :=
  T.filter fun t => decide (∀ x ∈ t, allowed S L x)

private theorem usedMono (h : L ⊆ K) : (used S L T).Sublist (used S K T) := by
  induction T with
  | nil => exact .slnil
  | cons t T ih =>
    unfold used at *
    rw [List.filter_cons,List.filter_cons]
    split
    · next d =>
      have e : ∀ x ∈ t, allowed S K x := fun x m => monotone h (of_decide_eq_true d x m)
      rw [if_pos (decide_eq_true e)]
      exact ih.cons₂ _
    split
    · exact ih.cons _
    exact ih

/-- The first appearance of a new paid label strictly increases the number
    of triangles whose three labels are now available. This works even if the
    supplied list enumerates the triangles in an unrelated order. -/
private theorem more (l : allowed S L a) (r : allowed S L b) (n : ¬allowed S L c)
    (e : ∃ t ∈ T, t.Perm [a,b,c]) :
    (used S L T).length < (used S (c::L) T).length := by
  obtain ⟨t,m,d⟩ := e
  have sub : L ⊆ c::L := fun _ u => List.mem_cons_of_mem _ u
  have step : t ∈ used S (c::L) T := by
    refine List.mem_filter.mpr ⟨m,decide_eq_true ?_⟩
    intro x k
    have q := d.mem_iff.mp k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    rcases q with rfl|rfl|rfl
    · exact monotone sub l
    · exact monotone sub r
    exact .inl List.mem_cons_self
  apply Nat.lt_of_not_ge
  intro small
  rw [←(usedMono sub).eq_of_length_le small] at step
  exact n (of_decide_eq_true (List.mem_filter.mp step).2 c (d.mem_iff.mpr (by simp)))

/-- A contact is either a mixed label or a difference of mixed labels
    occurring at equal opposite coordinates. -/
private def touch (S : List Nib) (i j : Nat) (F : List Gate) :=
  ∀ x ∈ wires F, ∀ y ∈ wires F, nib j x ≠ 0 → nib j x = nib j y →
    nib i x ^^^ nib i y ∈ S ∨ nib i x ^^^ nib i y = 0

private def triples (i j : Nat) (F : List Gate) (T : List (List Nib)) :=
  ∀ g ∈ F, nib j g.1 = 0 → nib j g.2 = 0 →
    nib i g.1 ≠ 0 → nib i g.2 ≠ 0 → nib i (val g) ≠ 0 →
    ∃ t ∈ T, t.Perm [nib i g.1, nib i g.2, nib i (val g)]

private theorem nextGate (contact : touch S i j F) (tri : triples i j F T)
    (g : Gate) (mg : g ∈ F) (m₁ : g.1 ∈ wires F) (m₂ : g.2 ∈ wires F)
    (z : (0 : Nib) ∈ L) (bill : L.length ≤ 5 + (used S L T).length)
    (l : good i j S L g.1) (r : good i j S L g.2) :
    ∃ K, L ⊆ K ∧ K.length ≤ 5 + (used S K T).length ∧ good i j S K (val g) := by
  have iv : nib i (val g) = nib i g.1 ^^^ nib i g.2 := nibXor _ _ _
  have jv : nib j (val g) = nib j g.1 ^^^ nib j g.2 := nibXor _ _ _
  have mv : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem mg)
  have ok : allowed S L 0 := .inl z
  by_cases d : nib j (val g) = 0
  · by_cases k : allowed S L (nib i (val g))
    · exact ⟨L, List.Subset.refl _, bill, fun _ => k, fun bad => (bad d).elim⟩
    have ne : nib i (val g) ≠ 0 := fun e => k (e ▸ ok)
    by_cases a : nib j g.1 = 0
    · have b : nib j g.2 = 0 := by bv_decide
      have u := l.1 a
      have v := r.1 b
      have lne : nib i g.1 ≠ 0 := by
        intro h
        exact k (by rw [show nib i (val g) = nib i g.2 by bv_decide]; exact v)
      have rne : nib i g.2 ≠ 0 := by
        intro h
        exact k (by rw [show nib i (val g) = nib i g.1 by bv_decide]; exact u)
      have inc := more u v k (tri g mg a b lne rne ne)
      refine ⟨nib i (val g)::L, fun _ t => List.mem_cons_of_mem _ t, ?_,
        fun _ => .inl List.mem_cons_self, fun bad => (bad d).elim⟩
      rw [List.length_cons]
      omega
    have w := contact _ m₁ _ m₂ a (by bv_decide)
    rw [←iv] at w
    exact (k (.inr ⟨w.resolve_right ne,by rw [iv]; exact nibAdd (l.2 a) (r.2 (by bv_decide))⟩)).elim
  refine ⟨L, List.Subset.refl _, bill, fun bad => (d bad).elim, ?_⟩
  intro _
  rw [iv]
  by_cases a : nib j g.1 = 0
  · have b : nib j g.2 ≠ 0 := by bv_decide
    have w := contact _ mv _ m₂ d (by bv_decide)
    rw [show nib i (val g) ^^^ nib i g.2 = nib i g.1 by bv_decide] at w
    exact nibAdd (useSeed (l.1 a) w) (r.2 b)
  by_cases b : nib j g.2 = 0
  · have w := contact _ mv _ m₁ d (by bv_decide)
    rw [show nib i (val g) ^^^ nib i g.1 = nib i g.2 by bv_decide] at w
    exact nibAdd (l.2 a) (useSeed (r.1 b) w)
  exact nibAdd (l.2 a) (r.2 b)

private theorem paid (s : Triple.Pair i j) (contact : touch S i j F) (tri : triples i j F T)
    (G : List Gate) (h : G ⊆ F) (wf : wellFormed G) :
    ∃ L, (0 : Nib) ∈ L ∧ L.length ≤ 5 + (used S L T).length ∧
      ∀ x ∈ wires G, good i j S L x := by
  induction G with
  | nil =>
    refine ⟨[0,1,2,4,8],by simp,Nat.le_add_right _ _,?_⟩
    have tab : inputs.all fun x => decide
        (nib i x ∈ ([0,1,2,4,8] : List Nib) ∧ (nib j x ≠ 0 → nib i x = 0)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    intro x m
    have q := of_decide_eq_true (List.all_eq_true.mp tab x m)
    exact ⟨fun _ => .inl q.1,fun d => by rw [q.2 d];exact nibZero _⟩
  | cons g G ih =>
    obtain ⟨⟨m₁,m₂⟩,old⟩ := wf_cons.mp wf
    obtain ⟨mg,hG⟩ := List.cons_subset.mp h
    obtain ⟨L,z,bill,ok⟩ := ih hG old
    have inc : wires G ⊆ wires F := by
      intro x m
      rcases List.mem_append.mp m with m|m
      · obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
        exact List.mem_append_left _ (List.mem_map_of_mem (hG k))
      exact List.mem_append_right _ m
    obtain ⟨K,d,cap,new⟩ := nextGate contact tri g mg (inc m₁) (inc m₂) z bill (ok _ m₁) (ok _ m₂)
    refine ⟨K,d z,cap,?_⟩
    intro x m
    rw [wires_cons] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact new
    exact goodMono d (ok _ m)

private theorem splitSize (S L : List Nib) :
    (seeds S L).length + (L.filter fun n => decide (n ∉ S)).length = L.length := by
  unfold seeds
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases k : x ∈ S <;> simp [k] at * <;> omega

private theorem ticketCount (S L A V : List Nib) (T : List (List Nib))
    (nd : A.Nodup) (ok : ∀ a ∈ A, allowed S L a)
    (bill : L.length ≤ 5 + (used S L T).length)
    (ind : (nibSums V).Nodup) (span : V ⊆ nibSums (seeds S L)) :
    A.length + V.length ≤ 5 + S.length + T.length := by
  have a : A.length ≤ (S ++ L.filter fun n => decide (n ∉ S)).length := by
    apply subLen nd
    intro x m
    by_cases w : x ∈ S
    · exact List.mem_append_left _ w
    exact List.mem_append_right _ (List.mem_filter.mpr
      ⟨(ok x m).resolve_right (fun z => w z.1),decide_eq_true w⟩)
  rw [List.length_append] at a
  have b := subLen ind (fun _ m => nibClosure span m)
  rw [nibSize,nibSize] at b
  have d := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp b
  have u : (used S L T).length ≤ T.length := List.length_filter_le _ _
  have := splitSize S L
  omega

private theorem short (V : List Nib) (nd : (nibSums V).Nodup) : V.length ≤ 4 := by
  let all : List Nib := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  have full : ∀ x : Nib, x ∈ all := by unfold all;native_decide
  have h := subLen nd (fun x _ => full x)
  rw [nibSize] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

private theorem contactSize (U : List (Nib × Nib)) (S : List Nib) (nd : S.Nodup)
    (contacts : ∀ x : Nib, x ∈ S ↔ x ≠ 0 ∧ ((∃ z ∈ U, z.1 = x) ∨
      (∃ a ∈ U, ∃ b ∈ U, a.2 = b.2 ∧ x = a.1 ^^^ b.1)))
    (V : List Nib) (cover : distinctKeys Prod.fst U ⊆ nibSums V) :
    S.length + 1 ≤ 2 ^ V.length := by
  have zero : (0 : Nib) ∉ S := fun m => ((contacts 0).mp m).1 rfl
  have nd' := List.nodup_cons.mpr ⟨zero,nd⟩
  rw [← nibSize,← List.length_cons (a := (0 : Nib))]
  apply subLen nd'
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact nibZero _
  rcases ((contacts x).mp m).2 with ⟨a,ha,rfl⟩ | ⟨a,ha,b,hb,_,rfl⟩
  · exact cover (MC.Bipolar.mem _ ha)
  exact nibAdd (cover (MC.Bipolar.mem _ ha)) (cover (MC.Bipolar.mem _ hb))

open Routes
private theorem getContact (p : Valid F) (s : Triple.Pair i j)
    (U : List (Nib × Nib))
    (cells : ∀ a b : Nib, (a,b) ∈ U ↔ ∃ g ∈ M F i j, nib i (val g) = a ∧ nib j (val g) = b)
    (contacts : ∀ x : Nib, x ∈ S ↔ x ≠ 0 ∧ ((∃ z ∈ U, z.1 = x) ∨
      (∃ a ∈ U, ∃ b ∈ U, a.2 = b.2 ∧ x = a.1 ^^^ b.1))) :
    touch S i j F := by
  have get (x : Mask) (m : x ∈ wires F) (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
      (nib i x, nib j x) ∈ U := by
    obtain ⟨g,u,_,k,t⟩ := fullMixed p s m a b
    exact (cells _ _).mpr ⟨g,u,k,t⟩
  intro x m y n d e
  by_cases z : nib i x ^^^ nib i y = 0
  · exact .inr z
  refine .inl ((contacts _).mpr ⟨z,?_⟩)
  have dy : nib j y ≠ 0 := e ▸ d
  by_cases a : nib i x = 0
  · exact .inl ⟨_,get y n (by bv_decide) dy,show nib i y = _ by bv_decide⟩
  by_cases b : nib i y = 0
  · exact .inl ⟨_,get x m a d,show nib i x = _ by bv_decide⟩
  exact .inr ⟨_,get x m a d,_,get y n b dy,e,rfl⟩

private theorem lowFace (i : Nat) (x : Mask) : low (face i x) = nib i x := by
  unfold low face
  bv_decide

private theorem getTriples (p : Valid F) (s : Triple.Pair i j)
    (tri : ∀ x ∈ Shear.freeSet F i j, ∀ y ∈ Shear.freeSet F i j,
      x ^^^ y ∈ Shear.freeSet F i j → low x ≠ 0 → low y ≠ 0 → low (x ^^^ y) ≠ 0 →
      ∃ t ∈ T, t.Perm [low x,low y,low (x ^^^ y)]) :
    triples i j F T := by
  intro g m a b l r ne
  obtain ⟨ma,mb⟩ := Flow.parents p m
  have mv : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem m)
  have q := tri _ (Shear.pureSet p s ma a) _ (Shear.pureSet p s mb b)
  rw [← faceVal,lowFace,lowFace,lowFace] at q
  exact q (Shear.pureSet p s mv (by rw [val,nibXor,a,b];rfl)) l r ne

private theorem pureLabels (p : Valid F) (s : Triple.Pair i j)
    (z : (0 : Nib) ∈ L) (all : ∀ x ∈ wires F, good i j S L x) :
    ∀ a ∈ distinctKeys low (Shear.freeSet F i j), allowed S L a := by
  have gate (x : Mask) (w : x ∈ wires F) (d : nib j x = 0) :
      allowed S L (low (face i x)) := by rw [lowFace];exact (all _ w).1 d
  have needed : (MC.Side.base ++ MC.Side.targets).map low ⊆
      0 :: ((inputs ++ outputs).filter fun x => nib j x == 0).map (nib i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro a m
  obtain ⟨x,u,rfl⟩ := (MC.Bipolar.spec _ _ _).mp m
  rcases List.mem_append.mp u with v|v
  · rcases List.mem_cons.mp (needed (List.mem_map_of_mem v)) with e|w
    · exact .inl (e ▸ z)
    obtain ⟨b,k,h⟩ := List.mem_map.mp w
    obtain ⟨r,t⟩ := List.mem_filter.mp k
    have bmem : b ∈ wires F := (List.mem_append.mp r).elim
      (fun a => List.mem_append_right _ a) (p.ok.2 _)
    exact h ▸ (all _ bmem).1 (beq_iff_eq.mp t)
  obtain ⟨g,t,rfl⟩ := List.mem_map.mp v
  obtain ⟨mg,hg⟩ := List.mem_filter.mp t
  exact gate _ (List.mem_append_left _ (List.mem_map_of_mem mg))
    (beq_iff_eq.mp (Bool.and_eq_true_iff.mp hg).2)

/-- Every pure triangle can create at most one new low label. Passing
    through mixed wires can supply at most the number of contacts minus
    the rank needed to generate the mixed labels in the first place. -/
theorem bound (p : Valid F) (s : Triple.Pair i j)
    (U : List (Nib × Nib))
    (cells : ∀ a b : Nib, (a,b) ∈ U ↔ ∃ g ∈ M F i j, nib i (val g) = a ∧ nib j (val g) = b)
    (S : List Nib) (nd : S.Nodup)
    (contacts : ∀ x : Nib, x ∈ S ↔ x ≠ 0 ∧ ((∃ z ∈ U, z.1 = x) ∨
      (∃ a ∈ U, ∃ b ∈ U, a.2 = b.2 ∧ x = a.1 ^^^ b.1)))
    (T : List (List Nib))
    (tri : ∀ x ∈ Shear.freeSet F i j, ∀ y ∈ Shear.freeSet F i j,
      x ^^^ y ∈ Shear.freeSet F i j → low x ≠ 0 → low y ≠ 0 → low (x ^^^ y) ≠ 0 →
      ∃ t ∈ T, t.Perm [low x,low y,low (x ^^^ y)]) :
    ∃ V : List Nib, (∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) ∧
      V.length ≤ (distinctKeys Prod.fst U).length ∧ V.length ≤ 4 ∧ S.length + 1 ≤ 2^V.length ∧
      (distinctKeys low (Shear.freeSet F i j)).length + V.length ≤ 5 + S.length + T.length := by
  obtain ⟨L,z,bill,ok⟩ := paid s (getContact p s U cells contacts) (getTriples p s tri)
    F (List.Subset.refl _) p.ok.1
  obtain ⟨V,h,ind,cover⟩ := basisNib (distinctKeys Prod.fst U) id
  simp only [List.map_id] at ind cover
  refine ⟨V,?_,h.length_le,short _ ind,contactSize U S nd contacts _ cover,?_⟩
  · intro g m
    exact cover (MC.Bipolar.mem Prod.fst ((cells _ _).mpr ⟨g,m,rfl,rfl⟩))
  apply ticketCount S L _ V T (MC.Bipolar.nodup _ _) (pureLabels p s z ok) bill ind
  intro a ma
  obtain ⟨⟨x,y⟩,m,e⟩ := (MC.Bipolar.spec _ _ _).mp (h.subset ma)
  change x = a at e
  subst a
  obtain ⟨g,t,rfl,rfl⟩ := (cells _ _).mp m
  obtain ⟨mg,v⟩ := List.mem_filter.mp t
  exact (ok _ (List.mem_append_left _ (List.mem_map_of_mem mg))).2
    (bne_iff_ne.mp (Bool.and_eq_true_iff.mp v).2)

end
end MC.Cut.Strip.Fold.Triad.TwoGap.Chrono
