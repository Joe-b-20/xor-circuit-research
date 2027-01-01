import LabelSets
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000

def ordered (A B : Word) := A.flatMap fun a => (B.erase a).map fun b => (a,b)

theorem orderSize (B : Word) : (ordered B B).length = B.length * (B.length-1) := by
  suffices ∀ A : Word, A ⊆ B → (ordered A B).length = A.length * (B.length-1) from this B (fun _ m => m)
  intro A sub
  induction A with
  | nil => simp [ordered]
  | cons a A ih =>
    obtain ⟨p,q⟩ := List.cons_subset.mp sub
    rw [show ordered (a::A) B = ((B.erase a).map fun b => (a,b)) ++ ordered A B by
      simp [ordered],List.length_append,List.length_map,List.length_erase_of_mem p,ih q,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

theorem orderMem {A B : Word} (nd : B.Nodup) {p : Mask × Mask} :
    p ∈ ordered A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ p.2 ≠ p.1 := by
  constructor
  · intro m
    obtain ⟨a,i,l⟩ := List.mem_flatMap.mp m
    obtain ⟨b,j,rfl⟩ := List.mem_map.mp l
    exact ⟨i,List.mem_of_mem_erase j,fun e => nd.not_mem_erase (by change b = a at e; exact e ▸ j : a ∈ B.erase a)⟩
  rintro ⟨i,j,k⟩
  exact List.mem_flatMap.mpr ⟨p.1,i,List.mem_map.mpr ⟨p.2,(List.mem_erase_of_ne k).mpr j,rfl⟩⟩

theorem orderND {A B : Word} (d : A.Nodup) (n : B.Nodup) : (ordered A B).Nodup := by
  induction A with
  | nil => simp [ordered]
  | cons a A ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    rw [show ordered (a::A) B = ((B.erase a).map fun b => (a,b)) ++ ordered A B by simp [ordered]]
    refine List.nodup_append.mpr ⟨?_,ih v,?_⟩
    · exact (n.erase a).map _ (fun x y k r => k (Prod.mk.inj r).2)
    intro p m q j eq
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    subst q
    exact u ((orderMem n).mp j).1

noncomputable section
open Classical
variable {t : Bool} {gs : List Gate}

def links (t : Bool) (gs : List Gate) (h : Mask) (L : Word) :=
  L.filter (fun e => decide (Touch gs (core t) h e))

def repLinks (t : Bool) (gs : List Gate) (h : Mask) := links t gs h (listed t gs)
def missLinks (t : Bool) (gs : List Gate) (h : Mask) := links t gs h (absent t gs)
def fullUse (t : Bool) (gs : List Gate) (h : Mask) :=
  if (repLinks t gs h).length = 3 then missLinks t gs h else []

def allContacts (t : Bool) (gs : List Gate) (H : Word) :=
  H.flatMap fun h => (repLinks t gs h ++ missLinks t gs h).map fun e => (h,e)
def fullLabels (t : Bool) (gs : List Gate) (H : Word) := H.flatMap (fullUse t gs)
def usedPairs (t : Bool) (gs : List Gate) (H : Word) :=
  H.flatMap fun h => ordered (missLinks t gs h) (missLinks t gs h)

theorem linkMem {h e : Mask} {L : Word} :
    e ∈ links t gs h L ↔ e ∈ L ∧ Touch gs (core t) h e := by simp [links]

theorem helperOk {h : Mask} (m : h ∈ helpers t gs) :
    h ∉ core t ∧ oddMask h = true := by
  simp [helpers,oddResults] at m;exact m.2

theorem repLimit (wf : wellFormed gs) (fr : Fresh gs) {h : Mask} (m : h ∈ helpers t gs) :
    (repLinks t gs h).length ≤ 3 ∧ ((repLinks t gs h).length = 3 → Full gs (core t) h) := by
  obtain ⟨p,q⟩ := helperOk m
  refine contactBounds wf fr p q ((listedND wf fr t).filter _) ?_
  intro e l
  obtain ⟨a,b⟩ := linkMem.mp l
  exact ⟨listedRep a,b⟩

theorem useMem (wf : wellFormed gs) (fr : Fresh gs) {h e : Mask} (m : h ∈ helpers t gs)
    (p : e ∈ fullUse t gs h) : Full gs (core t) h ∧ e ∈ absent t gs ∧ Touch gs (core t) h e := by
  unfold fullUse at p
  split at p
  · rename_i k;exact ⟨(repLimit wf fr m).2 k,linkMem.mp p⟩
  contradiction

theorem packLabels (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (fullLabels t gs (helpers t gs)).length ≤ (absent t gs).length ∧
    (usedPairs t gs (helpers t gs)).length ≤ (absent t gs).length * ((absent t gs).length-1) := by
  have dq : (absent t gs).Nodup := (evenND fr).filter _
  have dl (h : Mask) : (missLinks t gs h).Nodup := dq.filter _
  have nd (H : Word) (d : H.Nodup) (s : H ⊆ helpers t gs) :
      (fullLabels t gs H).Nodup ∧ (usedPairs t gs H).Nodup := by
    induction H with
    | nil => simp [fullLabels,usedPairs]
    | cons h H ih =>
      obtain ⟨a,b⟩ := List.nodup_cons.mp d
      obtain ⟨m,u⟩ := List.cons_subset.mp s
      obtain ⟨f,p⟩ := ih b u
      have k : (fullUse t gs h).Nodup := by unfold fullUse;split;exact dl h;simp
      simp only [fullLabels,usedPairs,List.flatMap_cons]
      refine ⟨List.nodup_append.mpr ⟨k,f,?_⟩,List.nodup_append.mpr ⟨orderND (dl h) (dl h),p,?_⟩⟩
      · intro e i g j r
        subst g
        obtain ⟨x,y,z⟩ := List.mem_flatMap.mp j
        obtain ⟨v,_,ie⟩ := useMem wf fr m i
        obtain ⟨w,_,ix⟩ := useMem wf fr (u y) z
        have eq := exclusive wf fr v w ie ix
        exact a (eq.symm ▸ y)
      · intro e i g j r
        subst g
        obtain ⟨x,y,z⟩ := List.mem_flatMap.mp j
        obtain ⟨l,o,n⟩ := (orderMem (dl h)).mp i
        obtain ⟨l',o',_⟩ := (orderMem (dl x)).mp z
        obtain ⟨hb,oh⟩ := helperOk m
        have hj : h ≠ x := fun w => a (w.symm ▸ y)
        exact n (oneCommon wf fr hb (helperOk (u y)).1 hj oh
          (linkMem.mp o).2 (linkMem.mp l).2 (linkMem.mp o').2 (linkMem.mp l').2)
  obtain ⟨a,b⟩ := nd (helpers t gs) ((ndOdd fr).filter _) (fun _ m => m)
  rw [← orderSize]
  refine ⟨subLen a ?_,subLen b ?_⟩
  · intro e m
    obtain ⟨x,y,z⟩ := List.mem_flatMap.mp m
    exact (useMem wf fr y z).2.1
  intro e m
  obtain ⟨x,_,z⟩ := List.mem_flatMap.mp m
  obtain ⟨i,j,k⟩ := (orderMem (dl x)).mp z
  exact (orderMem dq).mpr ⟨(linkMem.mp i).1,(linkMem.mp j).1,k⟩

theorem minimumContacts (ok : Run t gs) (fr : Fresh gs) :
    32 + ((helpers t gs).length : Int) + (absent t gs).length ≤
      (allContacts t gs (helpers t gs)).length + Y gs + HH t gs := by
  have a := (labelCounts ok.1 fr t).1
  have b := helpCount ok fr
  suffices (gs.length : Int) ≤ Y gs + (listed t gs).length + HH t gs +
      (allContacts t gs (helpers t gs)).length by omega
  apply mixedCover ok.1 fr
  intro g m h e w
  obtain ⟨hb,oh,oe,i,j,p⟩ := w
  have out : h ∈ gs.map val := by
    rcases List.mem_append.mp (allWires ok.1 m (p.mem_iff.mpr (by simp : h ∈ [h,i,e]))) with z|z
    · exact z
    exact False.elim (hb (List.mem_append.mpr (.inl z)))
  have hm : h ∈ helpers t gs := List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨out,oh⟩,by simp [hb]⟩
  have ev := evenMem t (allWires ok.1 m (p.mem_iff.mpr (by simp))) oe
  have touch : Touch gs (core t) h e := ⟨i,j,g,m,p⟩
  refine List.mem_flatMap.mpr ⟨h,hm,List.mem_map.mpr ⟨e,List.mem_append.mpr ?_,rfl⟩⟩
  by_cases l : e ∈ listed t gs
  · exact .inl (linkMem.mpr ⟨l,touch⟩)
  exact .inr (linkMem.mpr ⟨List.mem_filter.mpr ⟨ev,by simp [l]⟩,touch⟩)

private theorem quadratic (u : Nat) :
    2*u ≤ 2 + u*(u-1) ∧ 4*u ≤ 6 + u*(u-1) ∧ 6*u ≤ 12 + u*(u-1) := by
  induction u with
  | zero => decide
  | succ u ih =>
    by_cases v : u ≤ 2
    · have : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases this with rfl|rfl|rfl <;> decide
    have a : u * (u - 1) + u = u * u := by
      rw [← Nat.mul_succ, show (u-1).succ = u by omega]
    simp only [Nat.succ_sub_one,Nat.succ_mul]
    omega

theorem prices (wf : wellFormed gs) (fr : Fresh gs) {H : Word} (s : H ⊆ helpers t gs) :
    let n := (allContacts t gs H).length
    let a := (fullLabels t gs H).length
    let p := (usedPairs t gs H).length
    2*n ≤ 6*H.length + 2*a + p ∧ 4*n ≤ 14*H.length + 4*a + p ∧
    6*n ≤ 24*H.length + 6*a + p := by
  induction H with
  | nil => simp [allContacts,fullLabels,usedPairs]
  | cons h H ih =>
    obtain ⟨i,j⟩ := List.cons_subset.mp s
    have r := (repLimit wf fr i).1
    have k := quadratic (missLinks t gs h).length
    specialize ih j
    simp only [allContacts,fullLabels,usedPairs,List.flatMap_cons,List.length_append,
      List.length_map,List.length_cons,orderSize] at ih ⊢
    unfold fullUse at ih ⊢
    split <;> (try simp only [List.length_nil]) <;> omega

theorem incidence (ok : Run t gs) (fr : Fresh gs) :
    let q := (absent t gs).length
    let h := ((helpers t gs).length : Int)
    let b := Y gs + HH t gs
    let pairs := ((q*(q-1) : Nat) : Int)
    64 ≤ 4*h + 2*b + pairs ∧ 128 ≤ 10*h + 4*b + pairs ∧
    192 ≤ 18*h + 6*b + pairs := by
  obtain ⟨a,b⟩ := packLabels ok.1 fr t
  have k := prices (t:=t) (H:=helpers t gs) ok.1 fr (fun _ m => m)
  have l := minimumContacts ok fr
  dsimp only at *
  omega

#print axioms MC.Reverse.incidence
end
end MC.Reverse
