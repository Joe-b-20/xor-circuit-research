import MixedCatalog
import MixedValid

namespace MC.Side.Optimal
open Check
variable {H K L h k : List Val} {x y z t : N}

private theorem trip (p : H.Perm h) (u : Tri H x y z) :
    (x,y,z) ∈ triples h := by
  obtain ⟨a,m,b,n,l,rfl,rfl,rfl,u,v,w⟩ := u
  have f := p.append_left (base ++ targets)
  apply List.mem_flatMap.mpr
  refine ⟨a,f.mem_iff.mp m,List.mem_filterMap.mpr ⟨b,f.mem_iff.mp n,?_⟩⟩
  split
  · rfl
  · next bad => exact (bad (by simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem];exact ⟨⟨⟨u,v⟩,w⟩,f.mem_iff.mp l⟩)).elim

private theorem allowed (p : H.Perm h) (q : K.Perm k)
    (r : ∀ v ∈ targets, Common H K (low v)) :
    possible (intersection (data h) (data k)) = true := by
  let T := intersection (data h) (data k)
  let C := cap T 8
  apply Bool.or_eq_true_iff.mpr
  by_cases pos : (units.all C.contains && T.all (fun t =>
      !(C.contains t.1 && C.contains t.2.1) || C.contains t.2.2)) = true
  · right
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp pos
    have use (v : N) (m : Common H K v) : C.contains v = true := by
      induction m with
      | unit d => exact List.all_eq_true.mp a _ d
      | step _ _ c d l r =>
        have e := List.all_eq_true.mp b _ (List.mem_filter.mpr
          ⟨trip p c, List.contains_iff_mem.mpr (trip q d)⟩)
        simpa only [l,r,Bool.and_self,Bool.not_true,Bool.false_or] using e
    exact List.all_eq_true.mpr fun v m => use _ (r v m)
  · left
    exact Bool.not_eq_true' _ |>.mpr (Bool.eq_false_iff.mpr pos)

private theorem neighbor (p : H.Perm h) (q : K.Perm k) (s : k ∈ table)
    (r : ∀ v ∈ targets, Common H K (low v))
    (w : (x :: H.map low).Perm (y :: K.map low)) (d : x ≠ y) :
    (x,y) ∈ neighbors (data h) := by
  have perm := ((p.map low).symm.cons x).trans (w.trans ((q.map low).cons y))
  have xm : x ∈ k.map low := (List.mem_cons.mp (perm.mem_iff.mp List.mem_cons_self)).resolve_left d
  have ym : y ∈ h.map low := (List.mem_cons.mp (perm.mem_iff.mpr List.mem_cons_self)).resolve_left d.symm
  have e : (x,y) ∈ pairs (data h).ls (data k).ls := by
    let A := h.map low
    let B := k.map low
    have within (v : N) (m : v ∈ A.filter fun x => !(B.contains x)) : v = y := by
      obtain ⟨l,r⟩ := List.mem_filter.mp m
      have t := List.mem_cons.mp (perm.mem_iff.mp (List.mem_cons_of_mem x l))
      exact t.resolve_right (by simpa [B] using r)
    have same : near (data h).ls (data k).ls = true :=
      List.all_eq_true.mpr fun v u => List.all_eq_true.mpr fun w l =>
        beq_iff_eq.mpr ((within v u).trans (within w l).symm)
    rw [pairs,if_pos same]
    refine List.mem_flatMap.mpr ⟨y,ym,List.mem_filterMap.mpr ⟨x,xm,?_⟩⟩
    simp only [data,if_pos (And.intro d perm)]
  have ne := List.ne_nil_of_mem e
  refine List.mem_flatMap.mpr ⟨data k,List.mem_map_of_mem s,?_⟩
  simpa [ne,allowed p q r] using e

private theorem same (u : Tri H x x z) : False := by
  obtain ⟨a,_,b,_,_,p,q,r,_,_,n⟩ := u
  unfold low at p q r
  exact n (by bv_decide)

theorem exchange (o : Opt H) (d : Opt K) (e : Opt L)
    (ck : ∀ v ∈ targets, Common H K (low v))
    (cl : ∀ v ∈ targets, Common H L (low v))
    (pk : (x :: H.map low).Perm (y :: K.map low))
    (pl : (x :: H.map low).Perm (z :: L.map low)) : ¬ Tri H y z t := by
  obtain ⟨h,m,p⟩ := o
  obtain ⟨k,n,q⟩ := d
  obtain ⟨l,a,r⟩ := e
  intro u
  have b := List.all_eq_true.mp good (data h) (List.mem_map_of_mem m)
  have f := trip p u
  by_cases eq : x = y
  · subst y
    by_cases j : x = z
    · subst z;exact same u
    have w := neighbor p r a cl pl j
    have v := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp b _ w)).2
    simpa using List.all_eq_true.mp v _ f
  · have w := neighbor p q n ck pk eq
    obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b _ w)
    by_cases v : x = z
    · subst z
      simpa using List.all_eq_true.mp j _ f
    have z' := neighbor p r a cl pl v
    have yz := beq_iff_eq.mp (List.all_eq_true.mp i _ z')
    have : z = y := (Prod.mk.inj yz).2
    exact same (this ▸ u)

#print axioms exchange
end MC.Side.Optimal
