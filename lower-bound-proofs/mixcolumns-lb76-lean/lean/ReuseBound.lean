import Focused
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 6000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}

theorem focusND (wf : wellFormed gs) (fr : Fresh gs) (t : Bool)
    {H : Word} (n : H.Nodup) : (focusClaims t gs H).Nodup := by
  induction H with
  | nil => simp [focusClaims]
  | cons h H ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    simp only [focusClaims,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih q,?_⟩
    · unfold extraLinks
      split
      · simpa [allContacts] using allND wf fr t (H:=[h]) (by simp)
      simpa [claims] using claimsND wf fr t (H:=[h]) (by simp)
    intro a m b j e
    subst b
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,i,d⟩ := List.mem_flatMap.mp j
    obtain ⟨_,_,eq⟩ := List.mem_map.mp d
    exact p ((Prod.mk.inj eq).1 ▸ i)

theorem focusCount (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (listed t gs).length + (focusClaims t gs (helpers t gs)).length ≤
      (gs.filter (respected (colorAt t gs) (focused t gs))).length := by
  let L := (listed t gs).map fun x => ((0:Mask), x)
  let H := helpers t gs
  have d : L.Nodup := (listedND wf fr t).map _ (fun x y ne r => ne (Prod.mk.inj r).2)
  have b : (L ++ focusClaims t gs H).Nodup := by
    refine List.nodup_append.mpr ⟨d,focusND wf fr t ((ndOdd fr).filter _),?_⟩
    intro x m y n e
    subst y
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp n
    obtain ⟨_,_,eq⟩ := List.mem_map.mp i
    have oh := (helperOk (t:=t) (gs:=gs) mh).2
    rw [(Prod.mk.inj eq).1] at oh
    contradiction
  have s : L ++ focusClaims t gs H ⊆ focusBook t gs := by
    intro x m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp i
      obtain ⟨a,ha,b,hb,_,g,mg,p⟩ := listedRep mu
      have na : a ∉ anchors t gs := fun j => (helperOk (List.mem_filter.mp j).1).1 ha
      simpa only [if_neg na] using focusListed wf mg p (.inl ha) hb mu
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp i
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp i
    rcases List.mem_append.mp me with u|u
    · have ha : h ∈ anchors t gs := List.mem_filter.mpr ⟨mh,decide_eq_true (List.length_pos_of_mem u)⟩
      obtain ⟨l,b,hb,g,mg,p⟩ := linkMem.mp u
      simpa only [if_pos ha] using focusListed wf mg p (.inr ha) hb l
    exact focusUnlisted wf fr mh u
  simpa only [L,H,focusBook,List.length_append,List.length_map] using subLen b s

theorem reuseCost (t : Bool) (gs : List Gate) :
    repeatRank t gs + stat t gs reuse + (anchors t gs).length =
      ((focusClaims t gs (helpers t gs)).length : Int) := by
  rw [Int.add_right_comm,repeatCost]
  unfold stat
  generalize helpers t gs = H
  induction H with
  | nil => simp [focusClaims,claims,total]
  | cons h H ih =>
    simp only [focusClaims,claims,List.flatMap_cons,List.length_append,List.length_map,
      total_cons,extraLinks,reuse,uCount] at ih ⊢
    split <;> simp only [List.length_nil,Int.natCast_add,Int.natCast_zero] <;> omega

theorem reuseBound (ok : Run t gs) (fr : Fresh gs) :
    repeatRank t gs + stat t gs reuse ≤
    (if t then 28 else 20 : Int) + (engaged t gs (absent t gs)).length := by
  have a := room (colorAt t gs) (fun _ i => oddColor _ _ (boundary_odd _ _ i)) ok fr
    (K:=focused t gs) fun _ m => List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
  have b := focusCount ok.1 fr t
  have c := reuseCost t gs
  have size : (core t).length = 64 := by cases t <;> rfl
  rw [focused,List.length_append,List.length_append,List.length_append,size] at a
  unfold focused at b
  cases t <;> simp only [width,if_true,Bool.false_eq_true,if_false] at * <;> omega

#print axioms MC.Reverse.reuseBound
end
end MC.Reverse
