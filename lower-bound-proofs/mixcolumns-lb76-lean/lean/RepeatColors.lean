import ColorCount
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- Record the 12 (resp. 4) marks visible through a repeated helper. -/
@[noinline] def buildPairs (t : Bool) (M : Innovations.Tab) :=
  let f := fun x : Mask => M[x]?.getD 0
  (candidates t).flatMap fun p =>
    (core t).map fun b => (p.1 ^^^ b, f p.1 ^^^ f b)

def markPairs (t : Bool) := buildPairs t (Innovations.table t)

def markIndex (L : List (Mask × Mask)) :=
  L.foldl (fun M p => M.insert p.1 p.2) (∅ : Innovations.Tab)

@[noinline] def agreeOn (M : Innovations.Tab) (L : List (Mask × Mask)) :=
  L.all fun p => M[p.1]?.getD 0 == p.2

def consistent (L : List (Mask × Mask)) := agreeOn (markIndex L) L

theorem consistentMarks (t : Bool) : consistent (markPairs t) = true := by
  cases t <;> native_decide

theorem matching {L : List (Mask × Mask)} (a : consistent L = true) {x y : Mask} (m : (x,y) ∈ L) :
    (markIndex L)[x]?.getD 0 = y := beq_iff_eq.mp (List.all_eq_true.mp a _ m)

variable {t : Bool} {gs : List Gate} {h b e : Mask}
theorem repeatValue (wf : wellFormed gs) (fr : Fresh gs)
    (mh : h ∈ helpers t gs) (r : 2 ≤ rCount t gs h) (mb : b ∈ core t) :
    (markIndex (markPairs t))[h ^^^ b]?.getD 0 = lab t h ^^^ lab t b := by
  obtain ⟨hb,oh⟩ := helperOk mh
  have all (d) (md : d ∈ repLinks t gs h) : Represents gs (core t) d ∧ Touch gs (core t) h d :=
    ⟨listedRep (linkMem.mp md).1,(linkMem.mp md).2⟩
  obtain ⟨W,n,z,q⟩ := contactWitness (L:=repLinks t gs h) wf fr hb oh ((listedND wf fr t).filter _) all
  have bound := subLen n fun w mw => (q w mw).1
  unfold rCount at r
  have size : 2 ≤ (((Sharing.table (core t))[h]?).getD []).length := by omega
  have c : (h,((Sharing.table (core t))[h]?).getD []) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true size⟩
    cases eq : (Sharing.table (core t))[h]? with
    | none => simp [eq] at size
    | some v => rfl
  have i : (h ^^^ b,lab t h ^^^ lab t b) ∈ markPairs t :=
    List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr ⟨_,mb,rfl⟩⟩
  exact matching (consistentMarks t) i

end MC.Reverse
