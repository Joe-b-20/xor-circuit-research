import ColorLinks
import Distribution
import RankReduction

namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4000000
noncomputable section
variable {t : Bool} {gs : List Gate}

theorem allND (wf : wellFormed gs) (fr : Fresh gs) (t : Bool)
    {H : Word} (n : H.Nodup) : (allContacts t gs H).Nodup := by
  induction H with
  | nil => simp [allContacts]
  | cons h H ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    simp only [allContacts,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih q,?_⟩
    · have k : (repLinks t gs h ++ missLinks t gs h).Nodup := by
        refine List.nodup_append.mpr ⟨(listedND wf fr t).filter _,((evenND fr).filter _).filter _,?_⟩
        intro x i y j eq
        subst y
        have z := (List.mem_filter.mp (linkMem.mp j).1).2
        simp [(linkMem.mp i).1] at z
      exact k.map _ (fun x y ne r => ne (Prod.mk.inj r).2)
    intro a m b j e
    subst b
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,i,d⟩ := List.mem_flatMap.mp j
    obtain ⟨_,_,eq⟩ := List.mem_map.mp d
    exact p ((Prod.mk.inj eq).1 ▸ i)

theorem colorCount (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (listed t gs).length + (allContacts t gs (anchors t gs)).length ≤
      (gs.filter (projected t gs (extend t gs))).length := by
  let L := (listed t gs).map fun x => ((0:Mask), x)
  let H := anchors t gs
  have d : L.Nodup := (listedND wf fr t).map _ (fun x y ne r => ne (Prod.mk.inj r).2)
  have b : (L ++ allContacts t gs H).Nodup := by
    refine List.nodup_append.mpr ⟨d,allND wf fr t (((ndOdd fr).filter _).filter _),?_⟩
    intro x m y n e
    subst y
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp n
    obtain ⟨_,_,eq⟩ := List.mem_map.mp i
    have oh := (helperOk (t:=t) (gs:=gs) (List.mem_filter.mp mh).1).2
    rw [(Prod.mk.inj eq).1] at oh
    contradiction
  have s : L ++ allContacts t gs H ⊆ recordList t gs := by
    intro x m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp i
      obtain ⟨a,ha,b,hb,_,g,mg,p⟩ := listedRep mu
      have na : a ∉ anchors t gs := fun j => (helperOk (List.mem_filter.mp j).1).1 ha
      simpa [na] using recorded mg p (.inl ⟨ha,mu⟩) hb (inEvens wf mu)
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp i
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp i
    have ha : h ∈ anchors t gs := mh
    have both : e ∈ evens gs ∧ Touch gs (core t) h e := by
      rcases List.mem_append.mp me with u|u
      · exact ⟨inEvens wf (linkMem.mp u).1,(linkMem.mp u).2⟩
      exact ⟨(List.mem_filter.mp (linkMem.mp u).1).1,(linkMem.mp u).2⟩
    obtain ⟨l,b,hb,g,mg,p⟩ := both
    simpa [ha] using recorded mg p (.inr ha) hb l
  simpa only [L,H,recordList,List.length_append,List.length_map] using subLen b s

theorem darkCost (t : Bool) (gs : List Gate) :
    stat t gs dark + (helpers t gs).length + (allContacts t gs (anchors t gs)).length =
      (anchors t gs).length + ((allContacts t gs (helpers t gs)).length : Int) := by
  unfold stat anchors
  generalize helpers t gs = H
  induction H with
  | nil => simp [allContacts,total]
  | cons h H ih =>
    simp only [total_cons,List.filter_cons,decide_eq_true_eq,List.length_cons,dark,rCount,uCount] at ih ⊢
    by_cases z : (repLinks t gs h).length = 0
    · simp only [z,if_true,Nat.lt_irrefl,if_false,allContacts,List.flatMap_cons,
        List.length_append,List.length_map,Int.natCast_add,Int.natCast_one] at ih ⊢
      omega
    have p : 0 < (repLinks t gs h).length := by omega
    simp only [p,z,if_true,if_false,allContacts,List.flatMap_cons,List.length_append,
      List.length_map,List.length_cons,Int.natCast_add,Int.natCast_one] at ih ⊢
    omega

theorem globalColors (ok : Run t gs) (fr : Fresh gs) :
    (needBits t : Int) ≤ Y gs + HH t gs + stat t gs dark + ((absent t gs).flatMap (bill t)).length := by
  have a := spaceFor ok fr (K:=extend t gs) fun _ m =>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
  have b := colorCount ok.1 fr t
  have c := darkCost t gs
  have p := minimumContacts ok fr
  have k := (labelCounts ok.1 fr t).1
  have w := (evenSize gs t).1
  have size : (core t).length = 64 := by cases t <;> rfl
  rw [extend,List.length_append,List.length_append,size] at a
  unfold extend at b
  omega

theorem splitStat (t : Bool) (gs : List Gate) :
    incidenceRank t gs = stat t gs weightedU - stat t gs dark ∧
    coupledRank t gs = 2*stat t gs weightedU - 3*stat t gs dark := by
  unfold incidenceRank coupledRank stat
  generalize helpers t gs = H
  induction H with
  | nil => simp [total]
  | cons h H ih =>
    simp only [total_cons,plain,joint]
    omega

theorem ordinaryProved (ok : Run t gs) (fr : Fresh gs) : ordinaryBound t gs := by
  have c := globalColors ok fr
  have a := (aggregate ok.1 fr t).1
  have s := (splitStat t gs).1
  unfold ordinaryBound
  cases t <;> simp only [needBits,Bool.false_eq_true,if_true,if_false] at * <;> omega

theorem jointlyProved (ok : Run false gs) (fr : Fresh gs) : jointBound gs := by
  have c := globalColors ok fr
  have a := (aggregate ok.1 fr false).2
  have s := (splitStat false gs).2
  simp only [needBits,Bool.false_eq_true,if_false] at c
  unfold jointBound
  omega

#print axioms MC.Reverse.ordinaryProved
#print axioms MC.Reverse.jointlyProved
end
end MC.Reverse
