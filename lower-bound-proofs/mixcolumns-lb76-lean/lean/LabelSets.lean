import Contact
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 2500000
variable {t : Bool} {gs : List Gate} {h j e d : Mask}

def listed (t : Bool) (gs : List Gate) := (gs.filter (bb t)).map label
def evens (gs : List Gate) := (gs.map val).filter fun x => !oddMask x
def absent (t : Bool) (gs : List Gate) := (evens gs).filter fun x => !(listed t gs).contains x

theorem listedND (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) : (listed t gs).Nodup := by
  unfold listed
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have k := ih (wf_cons.mp wf).2 fr.2
    rw [List.filter_cons]
    split
    · rename_i h
      refine List.nodup_cons.mpr ⟨?_,k⟩
      intro m
      obtain ⟨a,u,e⟩ := List.mem_map.mp m
      obtain ⟨i,j⟩ := List.mem_filter.mp u
      exact noShared wf fr.1 i h j e.symm
    exact k

theorem listedRep (m : e ∈ listed t gs) : Represents gs (core t) e := by
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨i,j⟩ := List.mem_filter.mp u
  simp only [bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB] at j
  have oe : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  rcases j with (⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩
  · refine ⟨g.1,a,g.2,b,?_,g,i,?_⟩ <;>
      simp [label,boundary_odd _ _ a,boundary_odd _ _ b,eqn,val]
  · have l := boundary_odd _ _ a
    have r := boundary_odd _ _ b
    rw [oe,l] at r
    have n : oddMask g.2 = false := by simpa using r
    rw [label,if_pos l,if_neg (by simp [n])]
    refine ⟨g.1,a,val g,b,?_,g,i,.cons _ (.swap _ _ _)⟩
    rw [val,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · have l := boundary_odd _ _ a
    have r := boundary_odd _ _ b
    rw [oe,l] at r
    have n : oddMask g.1 = false := by simpa using r
    rw [label,if_neg (by simp [n])]
    refine ⟨g.2,a,val g,b,?_,g,i,(List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))⟩
    rw [val,BitVec.xor_comm g.1,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem evenMem (t : Bool) (m : e ∈ wires gs) (p : oddMask e = false) : e ∈ evens gs := by
  refine List.mem_filter.mpr ⟨?_,by simp [p]⟩
  rcases List.mem_append.mp m with m|m
  · exact m
  have := boundary_odd t e (List.mem_append.mpr (.inl m))
  simp [p] at this

theorem evenND (fr : Fresh gs) : (evens gs).Nodup := by
  have n : (gs.map val).Nodup := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      exact List.nodup_cons.mpr ⟨fun x => fr.1 (tailVal x),ih fr.2⟩
  exact n.filter _

theorem evenSize (gs : List Gate) (t : Bool) :
    ((evens gs).length : Int) = X gs + Y gs ∧
    (evens gs).length = (gs.filter (token t)).length + (gs.filter (outside t)).length := by
  have a : (evens gs).length + (oddResults gs).length = gs.length := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      cases q : oddMask (val g) <;> simp [evens,oddResults,q] at * <;> omega
  have := oddCount gs
  refine ⟨by omega,?_⟩
  clear a this
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [evens,List.map_cons,List.filter_cons] at *
    rw [← kindOdd t (val g)]
    unfold token outside at *
    cases kind t (val g) <;> simp [K.odd] <;> omega

theorem labelCounts (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    ((listed t gs).length : Int) + (absent t gs).length = X gs + Y gs ∧
    score t gs = (absent t gs).length + HH t gs := by
  let R := listed t gs
  let C := (evens gs).filter fun x => R.contains x
  have nd : C.Nodup := (evenND fr).filter _
  have a : C.length ≤ R.length := subLen nd fun x m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have b : R.length ≤ C.length := by
    apply subLen (listedND wf fr _)
    intro x m
    obtain ⟨u,hu,v,hv,eq,g,mg,pg⟩ := listedRep m
    have p : oddMask x = false := by rw [eq,odd_additive _ _,boundary_odd _ _ hu,boundary_odd _ _ hv];rfl
    exact List.mem_filter.mpr ⟨evenMem t (allWires wf mg (pg.mem_iff.mpr (by simp))) p,
      List.contains_iff_mem.mpr m⟩
  have parts (L : Word) : (L.filter (fun x => R.contains x)).length +
      (L.filter (fun x => !R.contains x)).length = L.length := by
    induction L with
    | nil => rfl
    | cons x xs ih => simp only [List.filter_cons];cases y : R.contains x <;> simp only [Bool.not_true,Bool.not_false, Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega
  have size : C.length + (absent t gs).length = (evens gs).length := parts (evens gs)
  obtain ⟨p,q⟩ := evenSize gs t
  have eq : R.length = (gs.filter (bb t)).length := List.length_map _
  change (R.length : Int) + _ = _ ∧ _
  unfold score extra N
  omega

def Mixed (t : Bool) (g : Gate) (h e : Mask) :=
  h ∉ core t ∧ oddMask h = true ∧ oddMask e = false ∧ ∃ b ∈ core t, (eqn g).Perm [h,b,e]

private theorem oddPair {g : Gate} {a b : Mask}
    (p : (eqn g).Perm [a,b,e]) (oa : oddMask a = true) (ob : oddMask b = true)
    (oe : oddMask e = false) (free : ¬(a ∈ core t ∧ b ∈ core t))
    (one : a ∈ core t ∨ b ∈ core t) : ∃ h e, Mixed t g h e := by
  rcases one with m|m
  · exact ⟨b,e,fun k => free ⟨m,k⟩,ob,oe,a,m,p.trans (.swap _ _ _)⟩
  exact ⟨a,e,fun k => free ⟨k,m⟩,oa,oe,b,m,p⟩

theorem mixed_or_paid (t : Bool) (g : Gate) :
    1 ≤ ee g + counted (bb t g) + (charge (core t) oddMask g : Int) ∨ ∃ h e, Mixed t g h e := by
  apply Classical.or_iff_not_imp_left.mpr
  intro n
  have d : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  have nn : bb t g ≠ true := by
    have : 0 ≤ ee g := by unfold ee;split <;> decide
    intro m;rw [m] at n;unfold counted at n;simp at n;omega
  have nc : charge (core t) oddMask g = 0 := by
    unfold ee counted at n;split at n <;> omega
  simp only [ne_eq,bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB] at nn
  cases a : oddMask g.1 <;> cases b : oddMask g.2 <;> simp [a,b] at d
  · unfold counted at n;simp [ee,a,b] at n;split at n <;> omega
  · apply oddPair (g:=g) (a:=g.2) (b:=val g) (e:=g.1)
      ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))) b d a (fun r => nn (.inr r))
    simp [charge,a,b,fee] at nc;exact Classical.or_iff_not_imp_left.mpr nc
  · apply oddPair (g:=g) (a:=g.1) (b:=val g) (e:=g.2)
      (.cons _ (.swap _ _ _)) a d b (fun r => nn (.inl (.inr r)))
    simp [charge,a,b,fee] at nc;exact Classical.or_iff_not_imp_left.mpr nc
  · apply oddPair (g:=g) (a:=g.1) (b:=g.2) (e:=val g)
      (.refl _) a b d (fun r => nn (.inl (.inl r)))
    simp [charge,a,b,fee] at nc;exact Classical.or_iff_not_imp_left.mpr nc

theorem mixedCover (wf : wellFormed gs) (fr : Fresh gs)
    (L : List (Mask × Mask)) (all : ∀ g ∈ gs, ∀ h e, Mixed t g h e → (h,e) ∈ L) :
    (gs.length : Int) ≤ Y gs + (listed t gs).length + HH t gs + L.length := by
  induction gs generalizing L with
  | nil => simp [Y,listed,HH,hh]
  | cons g gs ih =>
    have w := (wf_cons.mp wf).2
    have step : ((listed t (g::gs)).length : Int) =
        counted (bb t g) + (listed t gs).length := by
      simp only [listed,List.length_map,List.filter_cons];unfold counted;split <;> simp <;> omega
    rw [step,List.length_cons,show Y (g::gs) = ee g + Y gs by simp [Y],
      show HH t (g::gs) = (charge (core t) oddMask g : Int) + HH t gs by simp [HH,hh]]
    rcases mixed_or_paid t g with k|⟨h,e,m⟩
    · have := ih w fr.2 L (fun x a => all x (List.mem_cons_of_mem _ a))
      omega
    have paid := all g List.mem_cons_self h e m
    obtain ⟨_,_,_,b,_,p⟩ := m
    have tail : ∀ k ∈ gs, ∀ u v, Mixed t k u v → (u,v) ∈ L.erase (h,e) := by
      intro k a u v r
      apply (List.mem_erase_of_ne _).mpr (all _ (List.mem_cons_of_mem _ a) _ _ r)
      rintro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,c,_,q⟩ := r
      have same := (eqn_xor p).symm.trans (eqn_xor q)
      have bc : b = c := by bv_decide
      rw [bc] at p
      exact fr.1 (allWires w a (q.mem_iff.mpr (p.mem_iff.mp (by simp [eqn]))))
    have r := ih w fr.2 _ tail
    rw [List.length_erase_of_mem paid] at r
    have pos := List.length_pos_of_mem paid
    have u : 0 ≤ ee g := by unfold ee;split <;> decide
    have v : 0 ≤ counted (bb t g) := by unfold counted;split <;> decide
    omega
end MC.Reverse
