import LaneGeometry
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 4000000
noncomputable section
variable {t : Bool} {gs : List Gate} {h k u d l : Mask} {j : Nat}

def Rich (t : Bool) (gs : List Gate) (h : Mask) :=
  h ∈ helpers t gs ∧ rCount t gs h = 3

theorem located (wf : wellFormed gs) (fr : Fresh gs) (a : Rich t gs h) :
    site t h ∈ sites t := by
  have r := (fullSpec ((repLimit wf fr a.1).2 a.2)).1
  exact List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (spanOK t) _ r)).1

def Pool (t : Bool) (h k : Mask) := sums (differences (bucket t h)) (differences (bucket t k))

theorem filled (wf : wellFormed gs) (fr : Fresh gs) (a : Rich t gs h) (b : Rich t gs k)
    (ne : h ≠ k) (i : site t h = j) (v : site t k = j) :
    marker t j ∈ Pool t h k ∧
    ∀ u, site t u = j → 2 ≤ (bucket t u).length →
      covers (Pool t h k) (differences (bucket t u)) = true := by
  have A := (repLimit wf fr a.1).2 a.2
  have B := (repLimit wf fr b.1).2 b.2
  have p := ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (spanOK t) _ (fullSpec A).1)).2
  have q := List.all_eq_true.mp p _ (fullSpec B).1
  have r := nonadjacent wf fr ne A B
  unfold site at i v
  simp only [i,v,beq_eq_false_iff_ne.mpr ne,Bool.false_or,bne_self_eq_false,
    List.contains_iff_mem,Bool.or_eq_true,Bool.and_eq_true,false_or,r] at q
  refine ⟨q.1,?_⟩
  intro u y n
  have c : (u,bucket t u) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true n⟩
    unfold bucket at *
    cases e : (table (core t))[u]? with
    | none => simp [e] at n
    | some w => rfl
  have z := List.all_eq_true.mp q.2 _ (List.mem_map.mpr ⟨_,c,rfl⟩)
  unfold site at y
  simpa only [y,bne_self_eq_false,Bool.false_or] using z

theorem calm (wf : wellFormed gs) (fr : Fresh gs) (a : Rich t gs h)
    (m : u ∈ helpers t gs) (r : u ≠ h ∨ d ∈ absent t gs)
    {f : Mask → Bool} (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag u d (eqn g)) :
    Quiet f (differences (bucket t h)) := by
  apply quietDiff (b:=f h)
  intro w i
  obtain ⟨e,p,s⟩ := (fullSpec ((repLimit wf fr a.1).2 a.2)).2 w i
  obtain ⟨hb,oh⟩ := helperOk m
  by_cases same : u = h
  · subst u
    obtain ⟨od,no⟩ := unlisted (r.resolve_left (fun z => z rfl))
    have ne : d ≠ e := fun eq => no (eq.symm ▸ p)
    rw [readWitness hb oh od s tag,beq_eq_false_iff_ne.mpr ne,Bool.xor_false]
  exact offWitness hb oh s same tag

/-- Two full helpers occupy the whole position. No third repeated helper
and no detected marker may occupy it, in any fresh program. -/
theorem pairRule (wf : wellFormed gs) (fr : Fresh gs) (a : Rich t gs h) (b : Rich t gs k)
    (ne : h ≠ k) (i : site t h = j) (v : site t k = j) :
    (∀ l ∈ absent t gs, ¬ Detect t gs l (marker t j)) ∧
    (∀ u ∈ helpers t gs, site t u = j → 2 ≤ rCount t gs u → u = h ∨ u = k) := by
  obtain ⟨mark,cover⟩ := filled wf fr a b ne i v
  constructor
  · rintro l ml ⟨u,m,w,_,nw,read⟩
    obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag u l)
    have q := quietSum (calm wf fr a m (.inr ml) tag) (calm wf fr b m (.inr ml) tag) _ mark
    rw [read u m l ml f tag] at q
    simp [nw] at q
  intro u m z n
  apply Classical.byContradiction
  intro fail
  obtain ⟨x,y⟩ := not_or.mp fail
  have nd : (repLinks t gs u).Nodup := (listedND wf fr t).filter _
  unfold rCount at n
  generalize E : repLinks t gs u = L at nd n
  match L with
  | [] | [_] => simp at n
  | e::d::_ =>
    have ed : e ≠ d := (by simp at nd;exact nd.1.1)
    have get (l) (q : l ∈ repLinks t gs u) := witness3 (helperOk m).1
      (listedRep (linkMem.mp q).1) (linkMem.mp q).2
    obtain ⟨p,mp,P⟩ := get e (by rw [E];simp)
    obtain ⟨q,mq,Q⟩ := get d (by rw [E];simp)
    have od := listedEven (linkMem.mp (show e ∈ repLinks t gs u by rw [E];simp)).1
    obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag u e)
    obtain ⟨hb,oh⟩ := helperOk m
    have r1 := readWitness hb oh od P tag
    have r2 := readWitness hb oh od Q tag
    rw [beq_self_eq_true] at r1
    rw [beq_eq_false_iff_ne.mpr ed] at r2
    have neq : p ≠ q := by intro s;rw [s,r2] at r1;bv_decide
    have len : 2 ≤ (bucket t u).length :=
      subLen (xs:=[p,q]) (by simp [neq]) (by simp [bucket,mp,mq])
    have g := quietSum (calm wf fr a m (.inl x) tag) (calm wf fr b m (.inl y) tag)
    have hq := g.sub (cover u z len) _ (List.mem_flatMap.mpr ⟨_,mp,List.mem_map.mpr ⟨_,mq,rfl⟩⟩)
    rw [reduceEval,parity_append,r1,r2] at hq
    bv_decide
end
#print axioms MC.Lane.pairRule
end MC.Lane
