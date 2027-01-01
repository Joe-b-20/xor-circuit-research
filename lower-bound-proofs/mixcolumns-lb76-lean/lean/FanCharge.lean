import FanStable
namespace MC.Reverse.Four
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
open Classical
variable {gs : List Gate} {l : Mask}

def usingLabel (gs : List Gate) (l : Mask) :=
  gs.filter fun g => (eqn g).contains l

theorem usedAtMost (gs : List Gate) (l : Mask) :
    (usingLabel gs l).length ≤ degreeAt gs l := by
  induction gs with
  | nil => simp [usingLabel,degreeAt]
  | cons g gs ih =>
    simp only [usingLabel,degreeAt,List.filter_cons,List.contains_iff_mem,List.flatMap_cons,
      List.count_append] at ih ⊢
    split
    · rename_i m
      have := List.count_pos_iff.mpr m
      rw [List.length_cons];omega
    omega

theorem degreeCount (gs : List Gate) (l : Mask) :
    degreeAt gs l = (gs.map val).count l + (uses gs).count l := by
  induction gs with
  | nil => simp [degreeAt,uses]
  | cons g gs ih =>
    simp only [degreeAt,uses,eqn,List.flatMap_cons,List.count_append,List.map_cons,
      List.count_cons,List.count_nil] at ih ⊢
    omega

theorem usersDegree (fr : Fresh gs) (l : Mask) :
    (users gs l).length ≤ 1 + (uses gs).count l := by
  have nd : (users gs l).Nodup := (((ndOdd fr).filter _).filter _).filter _
  have n : (gs.map val).Nodup := by
    clear nd
    induction gs with
    | nil => simp
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fun m => fr.1 (tailVal m),ih fr.2⟩
  have a : (users gs l).length ≤ (usingLabel gs l).length := by
    refine numberBy nd (fun h g => ∃ b ∈ core false, (eqn g).Perm [h,b,l]) ?_ ?_
    · intro h i
      obtain ⟨_,_,b,mb,g,mg,p⟩ := user i
      exact ⟨g,List.mem_filter.mpr ⟨mg,List.contains_iff_mem.mpr (p.mem_iff.mpr (by simp))⟩,b,mb,p⟩
    intro h i j k g
    rintro ⟨b,mb,p⟩ ⟨c,mc,q⟩
    have e : [h,b].Perm [j,c] := (List.perm_append_right_iff [l]).mp (p.symm.trans q)
    have v := e.mem_iff.mp List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    exact v.resolve_right (fun a => (helperOk (user i).1).1 (a.symm ▸ mc))
  have y := usedAtMost gs l
  rw [degreeCount,n.count] at y
  split at y <;> omega

theorem asFee (fr : Fresh gs) (l : Mask) (A : Board) :
    ((users gs l).length : Int) ≤ 4 + 2 * fanFee ((primary A).count l + (uses gs).count l) := by
  have := usersDegree fr l
  unfold fanFee
  omega

theorem labelRate (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent false gs)
    (A : Board) :
    2*((users gs l).length : Int) + (bill false l).length ≤
      8 + 4*fanFee ((primary A).count l + (uses gs).count l) +
      (if l = 0x10101010 then 1 else 0) := by
  have a := asFee fr l A
  by_cases ne : l = 0x10101010
  · rw [if_pos ne];subst l
    have := special
    omega
  rw [if_neg ne]
  by_cases u : bill false l = []
  · rw [u,List.length_nil];omega
  have := (ordinary wf fr m u ne).2
  have : (bill false l).length ≤ 2 := capBill false l
  unfold fanFee
  omega


theorem filterPaid (L : Word) (p : Mask → Bool) (f : Mask → Int) (pos : ∀ x, 0 ≤ f x) :
    ((L.filter p).map f).sum ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have := pos x
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split <;> (try simp only [List.map_cons,List.sum_cons]) <;> omega

theorem aggregateFan (ok : Run false gs) (fr : Fresh gs) (A : Board) :
    2*(((absent false gs).map fun x => (users gs x).length).sum : Int) + 7 ≤
      8*((absent false gs).length : Int) + 4*fan gs A + Y gs + HH false gs + stat false gs dark := by
  let f := fun x => fanFee ((primary A).count x + (uses gs).count x)
  have pos : ∀ x, 0 ≤ f x := by intro x;unfold f fanFee;omega
  have aux (L : Word) (d : L.Nodup) (s : L ⊆ absent false gs) :
      2*((L.map fun x => (users gs x).length).sum : Int) + (L.flatMap (bill false)).length ≤
        8*(L.length : Int) + 4*(L.map f).sum + (if 0x10101010 ∈ L then 1 else 0) := by
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨i,j⟩ := List.cons_subset.mp s
      obtain ⟨no,nd⟩ := List.nodup_cons.mp d
      specialize ih nd j
      have k := labelRate ok.1 fr i A
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons,
        List.mem_cons,f]
      unfold f at ih
      by_cases e : x = 0x10101010
      · subst x; rw [if_neg no] at ih
        rw [if_pos rfl] at k
        rw [if_pos (.inl rfl)]
        omega
      rw [if_neg e] at k
      simp only [or_iff_right (Ne.symm e)]
      omega
  have a := aux (absent false gs) ((evenND fr).filter _) (List.Subset.refl _)
  have b : ((absent false gs).map f).sum ≤ fan gs A :=
    Int.le_trans (filterPaid (evens gs) _ _ pos) (filterPaid (gs.map val) _ _ pos)
  have h := globalColors ok fr
  simp only [needBits,Bool.false_eq_true,if_false] at h
  split at a <;> omega

def incidences (gs : List Gate) (H Q : Word) :=
  (Q.map fun l => (H.filter fun h => decide (Touch gs (core false) h l)).length).sum

theorem incCons (gs : List Gate) (H Q : Word) (h : Mask) :
    incidences gs (h::H) Q = (links false gs h Q).length + incidences gs H Q := by
  induction Q with
  | nil => simp [incidences,links]
  | cons l Q ih =>
    by_cases t : Touch gs (core false) h l <;>
      simp [incidences,links,List.filter_cons,t] at ih ⊢ <;> omega

theorem incCost (gs : List Gate) (H : Word) :
    let a := H.filter fun h => decide (0 < rCount false gs h)
    ((allContacts false gs H).length : Int) = H.length + total false gs H (fun r _ => extraR r)
      + total false gs H dark + incidences gs a (absent false gs) := by
  induction H with
  | nil =>
    have z (Q : Word) : incidences gs [] Q = 0 := by
      induction Q <;> simp_all [incidences]
    simp [total,allContacts,z]
  | cons h H ih =>
    simp only [total_cons,allContacts,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,List.filter_cons,decide_eq_true_eq,dark,extraR,rCount,uCount] at ih ⊢
    split
    · rw [if_neg (show ¬0 < (repLinks false gs h).length by omega)];omega
    rw [if_pos (show 0 < (repLinks false gs h).length by omega),incCons]; unfold missLinks at *;omega

theorem budget (ok : Run false gs) (fr : Fresh gs) (A : Board) :
    71 ≤ 6*((absent false gs).length : Int) + 4*fan gs A + 3*(Y gs + HH false gs) +
      3*stat false gs dark + 2*repeatRank false gs := by
  have g := aggregateFan ok fr A
  have b := minimumContacts ok fr
  have h := incCost gs (helpers false gs)
  unfold users anchors at g
  unfold repeatRank
  unfold stat at g ⊢
  unfold incidences at h
  omega
end
end MC.Reverse.Four
