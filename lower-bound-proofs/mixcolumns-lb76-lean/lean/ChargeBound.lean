import ChargeCatalogue
namespace MC.Reverse.Four
open MC.Short MC.Sharing
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000
variable {gs : List Gate} {h l b : Mask} {w : Word}

theorem entry (tr : w ∈ ((Sharing.table (core false))[h]?).getD [])
    (m : b ∈ core false) (eq : h ^^^ b = l) (u : bill false l ≠ []) :
    insertBit b w ∈ pool l := by
  have h1 : (h,((Sharing.table (core false))[h]?).getD []) ∈
      (Sharing.table (core false)).toList := by
    apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
    cases e : (Sharing.table (core false))[h]? with
    | none => simp [e] at tr
    | some v => rfl
  have f : 0 < (bill false l).length := List.length_pos_iff.mpr u
  rw [bill,List.length_map] at f
  change 0 < sizeAt (Mark.make (Mark.tagged false)) l at f
  have z : (l,insertBit b w) ∈ entries := by
    refine List.mem_flatMap.mpr ⟨_,h1,List.mem_flatMap.mpr ⟨b,m,?_⟩⟩
    dsimp only
    rw [eq,if_pos f]
    exact List.mem_map.mpr ⟨w,tr,rfl⟩
  have c := List.contains_iff_mem.mp (List.all_eq_true.mp accepted _ z)
  unfold pool formCap
  rw [bill,List.length_map]
  exact c

noncomputable section
open Classical

def users (gs : List Gate) (l : Mask) :=
  (anchors false gs).filter fun h => decide (Touch gs (core false) h l)

theorem user (m : h ∈ users gs l) :
    h ∈ helpers false gs ∧ 0 < rCount false gs h ∧ Touch gs (core false) h l := by
  obtain ⟨h,n⟩ := List.mem_filter.mp m
  exact ⟨(List.mem_filter.mp h).1,of_decide_eq_true (List.mem_filter.mp h).2,of_decide_eq_true n⟩

/-- The catalogue bounds actual helper contacts. Perturbing one chosen
gate proves that two contacts cannot occupy the same representation. -/
theorem count (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent false gs)
    (u : bill false l ≠ []) :
    (users gs l).length ≤ formCap l := by
  have nd : (users gs l).Nodup := (((ndOdd fr).filter _).filter _).filter _
  let P := fun h w => ∃ d ∈ repLinks false gs h, Connects false gs l (h,d) w
  refine Nat.le_trans (m:=(pool l).length) (numberBy nd P ?_ ?_) (List.length_take_le ..)
  · intro h i
    obtain ⟨mh,ne,b,mb,g,mg,pg⟩ := user i
    obtain ⟨d,md⟩ := List.exists_mem_of_length_pos ne
    obtain ⟨v,mv,r⟩ := witness3 (helperOk mh).1 (listedRep (linkMem.mp md).1) (linkMem.mp md).2
    have eq : h ^^^ b = l := by have := eqn_xor pg;bv_decide
    exact ⟨_,entry mv mb eq u,d,md,b,mb,g,mg,pg,v,r,rfl⟩
  intro h i j k w
  rintro ⟨d,hd,p⟩ ⟨e,_,q⟩
  have mh := (user i).1
  have mj := (user k).1
  have md := (linkMem.mp hd).1
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag h d)
  have v := evaluateContact m md mh mh p tag
  have r := evaluateContact m md mh mj q tag
  have eq : (h == j && d == e) = true := by
    rw [r] at v
    cases i : f l <;> simp [i] at v <;> simp [v]
  exact beq_iff_eq.mp ((Bool.and_eq_true _ _).mp eq).1

theorem ordinary (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent false gs)
    (u : bill false l ≠ []) (ne : l ≠ 0x10101010) :
    (users gs l).length ≤ (bill false l).length + 1 ∧ (users gs l).length ≤ 3 := by
  have t := count wf fr m u
  rw [formCap,countCap,if_neg ne] at t
  have x : (bill false l).length ≤ 2 := capBill false l
  omega

end
end MC.Reverse.Four
