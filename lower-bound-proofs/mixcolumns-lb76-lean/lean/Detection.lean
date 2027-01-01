import Picks
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {l d h j k : Mask} {w : Word}

theorem unlisted {x : Mask} (i : x ∈ absent t gs) :
    oddMask x = false ∧ x ∉ listed t gs := by
  obtain ⟨a,b⟩ := List.mem_filter.mp i
  exact ⟨by simpa using (List.mem_filter.mp a).2,by simpa using b⟩

theorem readCluster (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : w ∈ cluster t gs l j) (mh : h ∈ helpers t gs) (md : d ∈ absent t gs)
    {f : Mask → Bool} (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g)) :
    parity f w = (f l ^^ (d == l && h == j)) := by
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp u
  obtain ⟨b,mb,g,mg,pg,v,s,eq⟩ := (picked i me).1
  obtain ⟨od,nd⟩ := unlisted md
  obtain ⟨hb,oh⟩ := helperOk mh
  have dj : d ≠ j := fun a => by rw [a,(helperOk (neighborOK i).1).2] at od;contradiction
  have db : d ≠ b := fun a => by rw [a,boundary_odd _ _ mb] at od;contradiction
  have hl : h ≠ l := fun a => by rw [a,(unlisted m).1] at oh;contradiction
  have hn : h ≠ b := fun a => hb (a.symm ▸ mb)
  have de : d ≠ e := fun a => nd (a.symm ▸ (linkMem.mp me).1)
  have x : Sharing.flag h d [j,b,l] = (d == l && h == j) := by
    simp [Sharing.flag,dj,db,hl,hn,Bool.and_comm]
    congr 1 <;> apply Bool.eq_iff_iff.mpr <;> simp
  have z := readFlag tag mg pg
  change (f j ^^ (f b ^^ f l)) = Sharing.flag h d [j,b,l] at z
  rw [x] at z
  change Witness3 t gs j e v at s
  have s' : parity f v = f j := by
    by_cases same : h = j
    · subst j;rw [readWitness hb oh od s tag];rw [beq_eq_false_iff_ne.mpr de,Bool.xor_false]
    exact offWitness hb oh s same tag
  rw [eq,insertEval,s']
  bv_decide

/-- Response of a fixed boundary word to a perturbation at an arbitrary missing label. -/
def Detect (t : Bool) (gs : List Gate) (l : Mask) (w : Word) :=
  ∃ j ∈ helpers t gs, ∃ k ∈ helpers t gs, j ≠ k ∧
    ∀ h ∈ helpers t gs, ∀ d ∈ absent t gs, ∀ f : Mask → Bool,
      (∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g)) →
      parity f w = (d == l && ((h == j) ^^ (h == k)))

theorem identified (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (a : Detect t gs l w) (b : Detect t gs d w) : l = d := by
  obtain ⟨j,mj,k,_,ne,r⟩ := a
  obtain ⟨_,_,_,_,_,s⟩ := b
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag j l)
  have u := r j mj l m f tag
  rw [s j mj l m f tag] at u
  rw [beq_eq_false_iff_ne.mpr ne,beq_self_eq_true,beq_self_eq_true] at u
  simp at u
  exact u.1

def Marked (t : Bool) (gs : List Gate) (l : Mask) :=
  ∃ w ∈ markerWords t, Detect t gs l w

theorem fourWords (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (ne : j ≠ k)
    {a b c d : Word} {v : Mask} (iv : v ∈ neighbors t gs l)
    (ma : a ∈ cluster t gs l j) (mb : b ∈ cluster t gs l k)
    (mc : c ∈ cluster t gs l v) (md : d ∈ cluster t gs l v)
    (p : reduceWord (a ++ b ++ c ++ d) ∈ markerWords t) : Marked t gs l := by
  refine ⟨_,p,_,(neighborOK i).1,_,(neighborOK u).1,ne,?_⟩
  intro h mh e me f tag
  rw [reduceEval,parity_append,parity_append,parity_append,
    readCluster m i ma mh me tag,readCluster m u mb mh me tag,
    readCluster m iv mc mh me tag,readCluster m iv md mh me tag]
  bv_decide

theorem marksA (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (ne : j ≠ k)
    (p : routeA (markerWords t) (cluster t gs l j) (cluster t gs l k) = true) :
    Marked t gs l := by
  generalize ej : cluster t gs l j = A at p
  generalize ek : cluster t gs l k = B at p
  match A,B with
  | [a,b,c],[d,e] =>
    change (route _ a b c d || route _ a b c e) = true at p
    have act (x) (mx : x ∈ [d,e]) (q : route (markerWords t) a b c x = true) : Marked t gs l := by
      have w := List.contains_iff_mem.mp q

      refine ⟨_,w,_,(neighborOK i).1,_,(neighborOK u).1,ne,?_⟩
      intro h mh z mz f tag
      have r := fun y (my : y ∈ [a,b,c]) => readCluster m i (w:=y) (ej.symm ▸ my) mh mz tag
      rw [reduceEval,parity_append,parity_append,parity_append,r a (by simp),r b (by simp),
        r c (by simp),readCluster m u (w:=x) (ek.symm ▸ mx) mh mz tag]
      bv_decide
    rcases Bool.or_eq_true_iff.mp p with p|p
    · exact act d (by simp) p
    exact act e (by simp) p
  | [],_ | [_],_ | [_,_],_ | _::_::_::_::_,_ | _,[] | _,[_] | _,_::_::_::_ => simp [routeA] at p

theorem marksB (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (iv : h ∈ neighbors t gs l) (ne : j ≠ k)
    (size : rCount t gs h = 2)
    (p : routeB (markerWords t) (cluster t gs l j) (cluster t gs l k) (cluster t gs l h) = true) :
    Marked t gs l := by
  obtain ⟨a,ma,s⟩ := List.any_eq_true.mp p
  obtain ⟨b,mb,q⟩ := List.any_eq_true.mp s
  have r := (clusterSize t gs l h).trans size
  generalize eq : cluster t gs l h = C at r q
  match C with
  | [c,d] =>
    apply fourWords m i u ne iv ma mb (c:=c) (d:=d) (by rw [eq];simp) (by rw [eq];simp)
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using List.contains_iff_mem.mp q
  | [] | [_] | _::_::_::_ => simp at r

end
end MC.Reverse
