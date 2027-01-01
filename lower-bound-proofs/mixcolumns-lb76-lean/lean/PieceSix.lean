import PieceBoundary
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {t : Bool} {W : Word}

private theorem triple {L : Word} (n : L.Nodup) (s : L ⊆ core t) (l : L.length = 3) :
    ∃ A ∈ ((table (core t))[xx L]?).getD [], A.Perm L := by
  match L with
  | [a,b,c] =>
    have ord : ∃ u v w : Mask, u < v ∧ v < w ∧ [u,v,w].Perm [a,b,c] := by
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at n
      have ab : a ≠ b := n.1.1
      have ac : a ≠ c := n.1.2
      have bc : b ≠ c := n.2.1
      by_cases p : a < b
      · by_cases q : b < c
        · exact ⟨a,b,c,p,q,.refl _⟩
        by_cases r : a < c
        · exact ⟨a,c,b,r,by bv_decide,.cons _ (.swap _ _ _)⟩
        exact ⟨c,a,b,by bv_decide,p,(List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))⟩
      by_cases q : a < c
      · exact ⟨b,a,c,by bv_decide,q,.swap _ _ _⟩
      by_cases r : b < c
      · exact ⟨b,c,a,r,by bv_decide,(List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)⟩
      exact ⟨c,b,a,by bv_decide,by bv_decide,
        (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))⟩
    obtain ⟨u,v,w,i,j,r⟩ := ord
    have h : [u,v,w] ⊆ core t := fun _ m => s (r.mem_iff.mp m)
    refine ⟨_,table_spec.mpr ⟨u,h (by simp),v,h (by simp),w,h (by simp),i,j,?_,rfl⟩,r⟩
    rw [← xx_perm r];simp [xx,BitVec.xor_assoc]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

def sixRaw (t : Bool) :=
  (table (core t)).toList.flatMap fun p =>
    if p.2.length < 2 then [] else
      p.2.flatMap fun A => (p.2.filter fun B => decide ((A ++ B).Nodup)).map fun B => A ++ B

theorem rawComplete (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) (l : W.length = 6) :
    ∃ R ∈ sixRaw t, R.Perm W := by
  let A := W.take 3
  let B := W.drop 3
  have eq : A ++ B = W := List.take_append_drop _ _
  rw [← eq] at n s z
  have a : A.length = 3 := by simp [A,l]
  have b : B.length = 3 := by simp [B,l]
  obtain ⟨i,j⟩ := List.append_subset.mp s
  obtain ⟨x,u,r⟩ := triple (List.nodup_append.mp n).1 i a
  obtain ⟨y,v,h⟩ := triple (List.nodup_append.mp n).2.1 j b
  rw [sumAppend] at z
  have d : xx A = xx B := by bv_decide
  rw [← d] at v
  have diff : x ≠ y := by
    intro e
    have p := r.symm.trans (e ▸ h : x.Perm B)
    obtain ⟨w,m⟩ := List.exists_mem_of_length_pos (by omega : 0 < A.length)
    exact (List.nodup_append.mp n).2.2 _ m _ (p.mem_iff.mp m) rfl
  have k : (x++y).Nodup := (r.append h).nodup_iff.mpr n
  refine ⟨x++y,?_,by rw [← eq];exact r.append h⟩
  cases e : (table (core t))[xx A]? with
  | none => simp [e] at u
  | some Q =>
    simp only [e,Option.getD_some] at u v
    have lq : ¬ Q.length < 2 := by
      have wf := List.length_pos_of_mem ((List.mem_erase_of_ne diff.symm).mpr v :
        y ∈ Q.erase x)
      rw [List.length_erase_of_mem u] at wf;omega
    exact List.mem_flatMap.mpr ⟨(xx A,Q),Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e,
      by rw [if_neg lq];exact List.mem_flatMap.mpr ⟨x,u,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨v,decide_eq_true k⟩,rfl⟩⟩⟩

def keepOnce : List Word → List Word
  | [] => []
  | x::xs => if xs.contains x then keepOnce xs else x::keepOnce xs

theorem retain {R : List Word} (m : W ∈ R) : W ∈ keepOnce R := by
  induction R with
  | nil => simp at m
  | cons v R ih =>
    rw [keepOnce];split
    · rename_i i
      rcases List.mem_cons.mp m with rfl|j
      · exact ih (List.contains_iff_mem.mp i)
      exact ih j
    rcases List.mem_cons.mp m with rfl|j
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih j)

def sixList (t : Bool) := keepOnce ((sixRaw t).map fun v => v.mergeSort (· ≤ ·))

theorem complete (n : W.Nodup) (s : W ⊆ core t) (z : xx W = 0) (l : W.length = 6) :
    ∃ R ∈ sixList t, R.Perm W := by
  obtain ⟨u,m,h⟩ := rawComplete n s z l
  exact ⟨_,retain (List.mem_map.mpr ⟨u,m,rfl⟩),(List.mergeSort_perm _ _).trans h⟩

def positions (t : Bool) : List Nat := if t then [0,1,2,3,4,5,6] else [0,2,5,6,7]
def position (t : Bool) (R : Word) := (rows t).findIdx (fun y => R.contains y) % 8

def conflictOK (t : Bool) :=
  let L := sixList t
  L.all fun x => (positions t).contains (position t x) &&
    L.all fun y => position t x != position t y || x.any y.contains

theorem catalog : (sixList false).length = 60 ∧ (sixList true).length = 84 ∧
    conflictOK false ∧ conflictOK true := by native_decide
#print axioms MC.Pieces.complete
#print axioms MC.Pieces.catalog
end MC.Pieces
