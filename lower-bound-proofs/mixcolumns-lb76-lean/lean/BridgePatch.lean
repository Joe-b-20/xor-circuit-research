import BridgeRank
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 4000000
variable {gs : List Gate} {x y h i j e : Mask}

def patch (gs : List Gate) (h : Mask) := links true gs h (close gs)
def longAt (gs : List Gate) (h : Mask) := links true gs h (far gs)

theorem patchInfo (p : x ∈ patch gs h) : Near x 4 ∧
    ∃ a ∈ core true, h = a ^^^ x ∧ shade h = shade a ^^^ shade x := by
  obtain ⟨m,a,r,_,_,q⟩ := linkMem.mp p
  have nx : Near x 4 := of_decide_eq_true (List.mem_filter.mp m).2
  have d := eqn_xor q
  have nh : Near h 5 := d.symm ▸ (atom r).add nx
  exact ⟨nx,a,r,d,(smallLaw (atom r) nx nh (by decide) (by decide) (by decide) (by decide) d.symm).symm⟩

def Apart (gs : List Gate) (h i : Mask) :=
  ∀ x ∈ patch gs h, ∀ y ∈ patch gs i, ¬ (x = y ∨ Five.Link true gs x y)

theorem apart (n : Near (h ^^^ i) 4) (d : debt h i ≠ 0) : Apart gs h i := by
  intro x p y q v
  obtain ⟨nx,a,ma,ha,ra⟩ := patchInfo p
  obtain ⟨ny,c,mc,hc,rc⟩ := patchInfo q
  have ac := (atom ma).add (atom mc)
  have xy := linked v
  have u := smallLaw nx ny xy (by decide) (by decide) (by decide) (by decide) rfl
  have w := smallLaw (atom ma) (atom mc) ac (by decide) (by decide) (by decide) (by decide) rfl
  have k := smallLaw ac xy n (by decide) (by decide) (by decide) (by decide)
    (show (a ^^^ c) ^^^ (x ^^^ y) = h ^^^ i by bv_decide)
  apply d
  rw [debt,ra,rc,← k,← u,← w]
  bv_decide

theorem separate (p : At gs e h) (q : At gs e i) (d : asks e h ≠ asks e i) :
    Apart gs h i := by
  obtain ⟨n,k⟩ := requestPair p q
  apply apart (n.le (by decide))
  rw [← k];exact fun t => d (by bv_decide)

theorem splitPatch (gs : List Gate) (h : Mask) :
    (patch gs h).length + (longAt gs h).length = uCount true gs h := by
  have eq (f : Mask → Bool) : links true gs h ((absent true gs).filter f) =
      (missLinks true gs h).filter f := by
    simp only [links,missLinks,List.filter_filter]
    congr 1
    funext x;exact Bool.and_comm _ _
  unfold patch longAt close Peak.far
  rw [eq,eq]
  exact Five.splitLength _ _

theorem longSub (gs : List Gate) (h : Mask) : longAt gs h ⊆ far gs :=
  fun _ m => (linkMem.mp m).1

theorem patchSub (gs : List Gate) (h : Mask) : patch gs h ⊆ absent true gs :=
  fun _ m => (List.mem_filter.mp (linkMem.mp m).1).1

theorem aND (fr : Fresh gs) : (absent true gs).Nodup := (evenND fr).filter _
theorem patchND (fr : Fresh gs) (h : Mask) : (patch gs h).Nodup := ((aND fr).filter _).filter _
theorem longND (fr : Fresh gs) (h : Mask) : (longAt gs h).Nodup := ((aND fr).filter _).filter _

def Ample (gs : List Gate) := ∀ h ∈ shadow gs, 3 ≤ uCount true gs h

theorem positive (fr : Fresh gs) (a : Ample gs) (m : h ∈ shadow gs) :
    3 ≤ (patch gs h).length + (far gs).length := by
  have := a h m
  have := splitPatch gs h
  have := subLen (longND fr h) (longSub gs h)
  omega

theorem allLong (fr : Fresh gs) (a : Ample gs) (d : (far gs).length ≤ 2)
    (m : h ∈ shadow gs) (s : (patch gs h).length < 2) :
    ∀ e ∈ far gs, At gs e h := by
  intro e t
  refine ⟨m,?_⟩
  have v := a h m
  have k := splitPatch gs h
  by_cases u : e ∈ longAt gs h
  · exact (linkMem.mp u).2
  have y := subLen (List.nodup_cons.mpr ⟨u,longND fr h⟩) (List.cons_subset.mpr ⟨t,longSub gs h⟩)
  rw [List.length_cons] at y
  omega

theorem uniqueSmall (ok : Run true gs) (fr : Fresh gs) (a : Ample gs) (d : (far gs).length ≤ 2)
    (m : h ∈ shadow gs) (n : i ∈ shadow gs) (u : h ≠ i) :
    2 ≤ (patch gs h).length ∨ 2 ≤ (patch gs i).length := by
  by_cases v : 2 ≤ (patch gs h).length
  · exact .inl v
  right
  apply Nat.le_of_not_gt;intro w
  have r := positive fr a m
  obtain ⟨e,t⟩ := List.exists_mem_of_length_pos (show 0 < (far gs).length by omega)
  have p := allLong fr a d m (by omega)
  have q := allLong fr a d n w
  obtain ⟨mh,oh⟩ := helperOk (List.mem_filter.mp m).1
  have mi := (helperOk (List.mem_filter.mp n).1).1
  have l : far gs ⊆ [e] := by
    intro x z
    exact List.mem_singleton.mpr (oneCommon ok.1 fr mh mi u oh
      (p x z).2 (p e t).2 (q x z).2 (q e t).2)
  have := subLen (show (far gs).Nodup from (aND fr).filter _) l
  simp only [List.length_cons,List.length_nil] at this
  omega
end
end MC.Bridge
