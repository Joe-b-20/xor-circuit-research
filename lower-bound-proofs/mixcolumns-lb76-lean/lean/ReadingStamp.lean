import Stamp
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {l h j k : Mask} {w : Word}

theorem taggedChoice (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) :
    (h,cluster t gs l h) ∈ select (((tagged t)[l]?).getD []) (rCount t gs h) := by
  obtain ⟨mh,k,b,mb,g,_,pg⟩ := neighborOK i
  have eq : h ^^^ b = l := by have := eqn_xor pg;bv_decide
  have nd : (cluster t gs l h).Nodup := by
    simpa using chosenND wf fr m (H:=[h]) (by simp) (by simpa using i)
  let V := ((table (core t))[h]?).getD []
  have sub : cluster t gs l h ⊆ V.map (insertBit b) := by
    intro w j
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp j
    have a := (picked i u).2
    change _ ∈ V.map (insertBit (h ^^^ l)) at a
    rw [show h ^^^ l = b by bv_decide] at a
    exact a
  have r := subLen nd sub
  rw [clusterSize,List.length_map] at r
  have c : (h,V) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true (Nat.le_trans k r)⟩
    unfold V at r ⊢
    cases e : (table (core t))[h]? with
    | none => simp [e] at r;omega
    | some v => rfl
  have a := taggedEntry c mb
  rw [eq] at a
  rw [← clusterSize t gs l h]
  refine List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr ⟨cluster t gs l h,?_,rfl⟩⟩
  apply choice_mem (List.mem_singleton.mpr rfl) sub nd
  rw [clusterSize]
  have : rCount t gs h ≤ 3 := (repLimit wf fr mh).1
  omega

def Reads (t : Bool) (gs : List Gate) (l : Mask) (W : List Word) :=
  ∃ w ∈ W, Detect t gs l w

theorem singleton (r : Reads t gs l [w]) : Detect t gs l w := by
  obtain ⟨y,m,i⟩ := r
  rw [List.mem_singleton.mp m] at i
  exact i

theorem fourWords {W : List Word} (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (ne : j ≠ k)
    {a b c d : Word} {v : Mask} (iv : v ∈ neighbors t gs l)
    (ma : a ∈ cluster t gs l j) (mb : b ∈ cluster t gs l k)
    (mc : c ∈ cluster t gs l v) (md : d ∈ cluster t gs l v)
    (p : reduceWord (a ++ b ++ c ++ d) ∈ W) : Reads t gs l W := by
  refine ⟨_,p,_,(neighborOK i).1,_,(neighborOK u).1,ne,?_⟩
  intro h mh e me f tag
  rw [reduceEval,parity_append,parity_append,parity_append,
    readCluster m i ma mh me tag,readCluster m u mb mh me tag,
    readCluster m iv mc mh me tag,readCluster m iv md mh me tag]
  bv_decide

theorem marksA {W : List Word} (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (ne : j ≠ k)
    (p : routeA W (cluster t gs l j) (cluster t gs l k) = true) :
    Reads t gs l W := by
  generalize ej : cluster t gs l j = A at p
  generalize ek : cluster t gs l k = B at p
  match A,B with
  | [a,b,c],[d,e] =>
    change (route _ a b c d || route _ a b c e) = true at p
    have act (x) (mx : x ∈ [d,e]) (q : route W a b c x = true) : Reads t gs l W := by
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

theorem marksB {W : List Word} (m : l ∈ absent t gs) (i : j ∈ neighbors t gs l)
    (u : k ∈ neighbors t gs l) (iv : h ∈ neighbors t gs l) (ne : j ≠ k)
    (size : rCount t gs h = 2)
    (p : routeB W (cluster t gs l j) (cluster t gs l k) (cluster t gs l h) = true) :
    Reads t gs l W := by
  obtain ⟨a,ma,s⟩ := List.any_eq_true.mp p
  obtain ⟨b,mb,q⟩ := List.any_eq_true.mp s
  have r := (clusterSize t gs l h).trans size
  generalize eq : cluster t gs l h = C at r q
  match C with
  | [c,d] =>
    apply fourWords m i u ne iv ma mb (c:=c) (d:=d) (by rw [eq];simp) (by rw [eq];simp)
    simpa only [List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc] using List.contains_iff_mem.mp q
  | [] | [_] | _::_::_::_ => simp at r


theorem checkA {S : List Pick} {A B : Bundle} (pass : test t S = true)
    (c : (h,A) ∈ select S 3) (d : (j,B) ∈ select S 2) (n : (A ++ B).Nodup) :
    routeA [stamp t j] A B = true := by
  have p := (Bool.and_eq_true _ _).mp pass |>.1
  have z := List.all_eq_true.mp (List.all_eq_true.mp p _ c) _ d
  simpa [n] using z

theorem checkB {S : List Pick} {A B C : Bundle} (pass : test t S = true)
    (d : (h,A) ∈ select S 2) (e : (j,B) ∈ select S 2) (g : (k,C) ∈ select S 2)
    (n : (A ++ B).Nodup) (n3 : (A ++ B ++ C).Nodup)
    (nz : reduceWord (A ++ B ++ C).flatten ≠ []) :
    (directs t h A B C = true ∨ directs t j A B C = true) ∨ directs t k A B C = true := by
  have p := (Bool.and_eq_true _ _).mp pass |>.2
  have z := List.all_eq_true.mp (List.all_eq_true.mp p _ d) _ e
  simp only [n,decide_true,Bool.not_true,Bool.false_or] at z
  have r := List.all_eq_true.mp z _ g
  simpa only [n3,decide_true,Bool.not_true,Bool.false_or,Bool.or_eq_true,
    List.isEmpty_iff,nz,false_or] using r

def Owner (t : Bool) (gs : List Gate) (l : Mask) :=
  ∃ h ∈ neighbors t gs l, rCount t gs h = 2 ∧ Detect t gs l (stamp t h)

end
end MC.PrivateHelper
