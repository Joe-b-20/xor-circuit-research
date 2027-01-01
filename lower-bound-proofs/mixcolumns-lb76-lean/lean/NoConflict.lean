import NeedsProof
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 3000000
variable {t : Bool} {gs : List Gate} {A B : Diagram} {a b : Word} {p q : PrivateHelper.Pick}

theorem spillPair {x y : Mask} (ne : x ≠ y) (u : 3 ≤ degreeAt gs x) (v : 3 ≤ degreeAt gs y)
    (L : Word) (a : x ∈ L) (b : y ∈ L) : 2 ≤ (L.map (spill gs)).sum := by
  have one (z : Mask) (h : 3 ≤ degreeAt gs z) (S : Word) (m : z ∈ S) :
      1 ≤ (S.map (spill gs)).sum := by
    induction S with
    | nil => contradiction
    | cons w S ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp m with rfl | m
      · unfold spill;omega
      specialize ih m;omega
  induction L with
  | nil => contradiction
  | cons w L ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases X : x = w
    · subst w
      have := one y v _ ((List.mem_cons.mp b).resolve_left ne.symm)
      unfold spill at *;omega
    by_cases Y : y = w
    · subst w
      have := one x u _ ((List.mem_cons.mp a).resolve_left ne)
      unfold spill at *;omega
    specialize ih ((List.mem_cons.mp a).resolve_left X) ((List.mem_cons.mp b).resolve_left Y)
    omega

theorem noExcess (r : overflowAt t gs ≤ 1) (u : Live t gs A) (v : Live t gs B) :
    ¬ excess (needs A ++ needs B) = true := by
  intro e
  obtain ⟨x,i,s⟩ := List.any_eq_true.mp e
  obtain ⟨y,j,d⟩ := List.any_eq_true.mp s
  have read (x K) (m : (x,K) ∈ needs A ++ needs B) : Demands t gs x K :=
    (List.mem_append.mp m).elim (needAt u) (needAt v)
  obtain ⟨a,h⟩ := hot read (List.mem_filter.mp i).2
  obtain ⟨b,k⟩ := hot read (List.mem_filter.mp j).2
  have f := spillPair (bne_iff_ne.mp d) h k _ a b
  unfold overflowAt at r
  omega

theorem silent {h d : Mask} {f : Mask → Bool}
    (u : Live t gs A) (i : p ∈ A.2.2) (mh : h ∈ helpers t gs) (md : d ∈ absent t gs)
    (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g))
    : Quiet f (differences p.2) := by
  obtain ⟨n,e⟩ := u.2.2 _ i
  exact quietDiff (fun w j => readCluster u.1 n (e.subset j) mh md tag)

theorem noClash (wf : wellFormed gs) (fr : Fresh gs) (u : Live t gs A) (v : Live t gs B) :
    ¬ clash t A B = true := by
  intro c
  obtain ⟨p,i,s⟩ := List.any_eq_true.mp c
  obtain ⟨q,j,r⟩ := List.any_eq_true.mp s
  obtain ⟨ne,any⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨a,ma,d⟩ := List.any_eq_true.mp any
  obtain ⟨b,mb,o⟩ := List.any_eq_true.mp d
  obtain ⟨ab,z⟩ := Bool.and_eq_true_iff.mp o
  obtain ⟨np,ep⟩ := u.2.2 _ i
  obtain ⟨nq,eq⟩ := v.2.2 _ j
  rcases Bool.or_eq_true_iff.mp z with y|y
  · obtain ⟨e,me,rfl⟩ := List.mem_map.mp (eq.subset ma)
    obtain ⟨l,ml,rfl⟩ := List.mem_map.mp (eq.subset mb)
    have el : e ≠ l := by intro w;subst l;simp at ab
    obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag q.1 e)
    have read := fun {g : Mask} (mg : g ∈ neighbors t gs A.2.1) {d : Mask}
        (md : d ∈ repLinks t gs g) => evaluateContact u.1 (linkMem.mp me).1
          (neighborOK nq).1 (neighborOK mg).1 (picked mg md).1 tag
    have z : Quiet f (differences p.2) := by
      apply quietDiff (b:=f A.2.1)
      intro w mw
      obtain ⟨d,md,rfl⟩ := List.mem_map.mp (ep.subset mw)
      have r := read np md
      have n : q.1 ≠ p.1 := (bne_iff_ne.mp ne).symm
      simpa [beq_eq_false_iff_ne.mpr n] using r
    have R := z _ (List.contains_iff_mem.mp y)
    have Q := fun {d : Mask} (md : d ∈ repLinks t gs q.1) => evaluateContact v.1 (linkMem.mp me).1
          (neighborOK nq).1 (neighborOK nq).1 (picked nq md).1 tag
    rw [reduceEval,parity_append,Q me,Q ml] at R
    simp [el] at R
  obtain ⟨h,m,k,_,hk,fires⟩ := u.2.1
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag h A.2.1)
  have R := silent u i m u.1 tag _ (List.contains_iff_mem.mp y)
  rw [reduceEval,parity_append,parity_append,fires _ m _ u.1 _ tag,
    readCluster v.1 nq (eq.subset ma) m u.1 tag,readCluster v.1 nq (eq.subset mb) m u.1 tag] at R
  simp [hk] at R
end MC.Lane
