import CoreTable
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Distance
set_option maxHeartbeats 5200000
set_option maxRecDepth 8500

noncomputable section
open Classical
variable {gs : List Gate} {x y z h i j : Mask}

attribute [local irreducible] mix Distance.wt MC.Sharing.col stamp
theorem token (a : x ∈ core true) : (x,shade x) ∈ tokens := by
  change x ∈ inputs ++ (List.range 32).map col at a
  rcases List.mem_append.mp a with a|a
  · rw [seen (i:=1) (atoms.1 _ a) (by decide)]
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,a,rfl⟩))
  obtain ⟨k,m,rfl⟩ := List.mem_map.mp a
  have t : (List.range 32).all (fun k =>
      mix (unit k) ^^^ 0 == col k && decide (Distance.wt (unit k) + Distance.wt 0 ≤ 1)) = true := by native_decide
  obtain ⟨u,v⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp t _ m)
  have s : Shows (col k) (stamp (unit k)) 1 :=
    ⟨unit k,0,beq_iff_eq.mp u,of_decide_eq_true v,rfl⟩
  rw [seen s (by decide)]
  exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k,m,rfl⟩))

theorem vanish (a : x ∈ core true) (b : y ∈ core true) (c : z ∈ core true)
    (u : h ∈ repeaters) (v : i ∈ repeaters) (w : j ∈ repeaters)
    (e : x ^^^ y ^^^ z = h ^^^ i ^^^ j) :
    shade x ^^^ shade y ^^^ shade z = 0 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp checked _ (token a)) _ (token b)) _ (token c)
  rcases Bool.or_eq_true _ _ |>.mp t with k|k
  · exact beq_iff_eq.mp k
  have m : x ^^^ y ^^^ z ^^^ h ∈ doubles repeaters := by
    exact List.mem_flatMap.mpr ⟨i,v,List.mem_map.mpr ⟨j,w,by bv_decide⟩⟩
  have r : (Std.HashSet.ofList (doubles repeaters)).contains (x ^^^ y ^^^ z ^^^ h) = true := Std.HashSet.contains_iff_mem.mpr
    (Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr m))
  have q := List.all_eq_true.mp k _ u
  simp only [r, Bool.not_true, Bool.false_eq_true] at q

theorem repeated (wf : wellFormed gs) (fr : Fresh gs)
    (mh : h ∈ helpers true gs) (r : 2 ≤ rCount true gs h) : h ∈ repeaters ∧ shade h = 0 := by
  obtain ⟨hb,oh⟩ := helperOk mh
  have all (d) (md : d ∈ repLinks true gs h) : Represents gs (core true) d ∧ Touch gs (core true) h d :=
    ⟨listedRep (linkMem.mp md).1,(linkMem.mp md).2⟩
  obtain ⟨W,n,z,q⟩ := contactWitness (L:=repLinks true gs h) wf fr hb oh ((listedND wf fr true).filter _) all
  have bound := subLen n fun w mw => (q w mw).1
  have pos : 0 < rCount true gs h := by omega
  unfold rCount at r
  have size : 2 ≤ (((Sharing.table (core true))[h]?).getD []).length := by omega
  have c : (h,((Sharing.table (core true))[h]?).getD []) ∈ candidates true := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true size⟩
    cases eq : (Sharing.table (core true))[h]? with
    | none => simp [eq] at size
    | some v => rfl
  have hh : h ∈ repeaters := List.mem_map.mpr ⟨_,c,rfl⟩
  refine ⟨hh,?_⟩
  obtain ⟨e,me⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨k,a,ma,_,_,p⟩ := linkMem.mp me
  obtain ⟨b,mb,d,md,de,_⟩ := listedRep k
  have eq := eqn_xor p
  have u := vanish ma mb md hh hh hh (by bv_decide)
  have K := smallLaw (atom ma) (Ten.pair k) (oddThree pos)
    (by decide) (by decide) (by decide) (by decide) eq.symm
  have V := smallLaw (atom mb) (atom md) (Ten.pair k)
    (by decide) (by decide) (by decide) (by decide) de.symm
  rw [← K,← V,← BitVec.xor_assoc,u]

theorem decompose (wf : wellFormed gs) (fr : Fresh gs) (m : x ∈ Ten.active gs) :
    ∃ h ∈ repeaters, ∃ a ∈ core true, x = a ^^^ h ∧ shade x = shade a := by
  obtain ⟨h,u⟩ := List.exists_mem_of_ne_nil _ (of_decide_eq_true (List.mem_filter.mp m).2)
  obtain ⟨mh,r,a,ma,_,_,p⟩ := neighborOK u
  obtain ⟨v,s⟩ := repeated wf fr mh r
  have e : x = a ^^^ h := by have := eqn_xor p;bv_decide
  refine ⟨h,v,a,ma,e,?_⟩
  have k := smallLaw (atom ma) (oddThree (gs:=gs) (x:=h) (by omega)) (four m)
    (by decide) (by decide) (by decide) (by decide) e.symm
  bv_decide

theorem activeZero (wf : wellFormed gs) (fr : Fresh gs)
    (mx : x ∈ Ten.active gs) (my : y ∈ Ten.active gs) (mz : z ∈ Ten.active gs)
    (e : x = y ^^^ z) : shade x ^^^ shade y ^^^ shade z = 0 := by
  obtain ⟨h,mh,a,ma,ea,sa⟩ := decompose wf fr mx
  obtain ⟨i,mi,b,mb,eb,sb⟩ := decompose wf fr my
  obtain ⟨j,mj,c,mc,ec,sc⟩ := decompose wf fr mz
  rw [sa,sb,sc]
  exact vanish ma mb mc mh mi mj (by bv_decide)
end
#print axioms MC.Island.activeZero
end MC.Island
