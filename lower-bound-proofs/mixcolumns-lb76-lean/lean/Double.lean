import BoundaryUse

namespace MC.Reverse
open MC.Sharing MC.Short
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def originKey (t : Bool) := vector (start t) ⊕ₘ vector (stop t)
def oddResults (gs : List Gate) := (gs.map val).filter oddMask
def NoLeaf (t : Bool) (gs : List Gate) :=
  ∀ x ∈ oddResults gs, x ∉ core t → 2 ≤ (uses gs).count x

theorem switchKey (t : Bool) :
    vector (flip (start t)) ⊕ₘ vector (flip (stop t)) = originKey (!t) := by
  have inv (A : Board) : flip (flip A) = A := by simp [flip,List.map_map,Function.comp_def]
  change vector (flip (start t)) ⊕ₘ vector (flip (flip (start (!t)))) =
    vector (start (!t)) ⊕ₘ vector (flip (start (!!t)))
  rw [Bool.not_not,inv,symV]

theorem masses (t : Bool) : massO (rows t) = 32 ∧ massO inputs = 32 := by
  cases t <;> native_decide

variable {t : Bool} {gs ds ls : List Gate} {U V : Word}

theorem counts (h : Flow (start t) (stop t) gs ds U V) :
    massO U = 2*X ds ∧ massO V = 2*X gs := by
  obtain ⟨a,b,c,d,_⟩ := endpoints t
  have f := h.oddL
  have g := h.oddR
  change primary (start t) = _ at a
  change massO (primary (start t)) + 2*X gs = massO (primary (stop t)) + massO V at f
  rw [a,c,(masses t).1,(masses t).2] at f
  rw [b,d,(masses (!t)).1,(masses t).2] at g
  omega

theorem traceCount (h : Flow (start t) (stop t) gs ds U V) (x : Mask) :
    (rows t).count x + (uses gs).count x = inputs.count x + (gs.map val).count x + V.count x ∧
    (rows (!t)).count x + (uses ds).count x = inputs.count x + (ds.map val).count x + U.count x := by
  obtain ⟨a,b,c,d,_⟩ := endpoints t
  have f := h.countL x
  have g := h.countR x
  change (primary (start t)).count x + _ = (primary (stop t)).count x + _ + _ at f
  rw [a,c] at f
  rw [b,d] at g
  exact ⟨f,g⟩

theorem usedWire {x : Mask} (wf : wellFormed gs) (m : x ∈ uses gs) : x ∈ wires gs := by
  obtain ⟨g,h,p⟩ := List.mem_flatMap.mp m
  exact allWires wf h (by simp [eqn] at *;exact p.imp_right Or.inl)

theorem fans {x : Mask} {S : Word} (m : x ∈ gs.map val) (b : x ∉ core t)
    (pos : x ∈ S)
    (c : (rows t).count x + (uses gs).count x = inputs.count x + (gs.map val).count x + S.count x) :
    2 ≤ (uses gs).count x := by
  have no : x ∉ rows t := fun z => b (List.mem_append.mpr (.inr z))
  rw [List.count_eq_zero_of_not_mem no] at c
  have := List.count_pos_iff.mpr m
  have := List.count_pos_iff.mpr pos
  omega

theorem noLeaf (h : History (start t) (stop t) gs ds) : NoLeaf (!t) ds := by
  obtain ⟨U,V,f,o⟩ := h
  intro x m b
  obtain ⟨i,j⟩ := List.mem_filter.mp m
  have p := o _ i j
  rw [(endpoints t).2.2.2.1] at p
  exact fans i b ((List.mem_append.mp p).resolve_right (fun z => b (List.mem_append.mpr (.inr z))))
    (traceCount f x).2

theorem oddCount (gs : List Gate) :
    (oddResults gs).length + X gs + Y gs = (gs.length : Int) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [show X (g::gs) = oo g + X gs by simp [X],
        show Y (g::gs) = ee g + Y gs by simp [Y], List.length_cons]
    simp only [oddResults,List.map_cons,List.filter_cons] at *
    rw [show oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) from odd_additive _ _]
    unfold oo ee
    cases oddMask g.1 <;> cases oddMask g.2 <;> simp <;> omega

theorem ndOdd (fr : Fresh gs) : (oddResults gs).Nodup := by
  have n : (gs.map val).Nodup := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      exact List.nodup_cons.mpr ⟨fun x => fr.1 (tailVal x),ih fr.2⟩
  exact n.filter _

theorem memberOfOrigin (ok : Run t gs) (h : Flow (start t) (stop t) gs ds U V)
    {x : Mask} (m : x ∈ V) : x ∈ wires gs := by
  have c := (traceCount h x).1
  have n := List.count_pos_iff.mpr m
  by_cases e : x ∈ rows t
  · exact ok.2 (List.mem_append.mpr (.inr e))
  rw [List.count_eq_zero_of_not_mem e] at c
  exact usedWire ok.1 (List.count_pos_iff.mp (by omega))

theorem double (ok : Run t gs) (mid : Run (!t) ds) (_endOK : Run t ls)
    (fmid : Fresh ds) (final : Fresh ls)
    (h : History (start t) (stop t) gs ds)
    (j : History (start (!t)) (stop (!t)) ds ls)
    (len : ls.length = gs.length) :
    X ls = X gs ∧ oddResults ls ⊆ oddResults gs ∧ Y gs ≤ Y ls ∧
    (Y gs = Y ls → (∀ x, x ∈ oddResults gs ↔ x ∈ oddResults ls) ∧ NoLeaf t gs) := by
  obtain ⟨U,V,f,_⟩ := h
  obtain ⟨R,S,g,odd⟩ := j
  have a := f.back
  rw [switchKey] at a
  have eq := a.unique g.front mid.1 fmid
  subst R
  have q := (counts f).2
  have p := (counts g).1
  have xeq : X ls = X gs := by omega
  rw [(endpoints (!t)).2.2.2.1,Bool.not_not] at odd
  have sub : oddResults ls ⊆ oddResults gs := by
    intro x m
    obtain ⟨l,r⟩ := List.mem_filter.mp m
    have on : x ∈ wires gs := by
      rcases List.mem_append.mp (odd x l r) with v|w
      · exact memberOfOrigin ok f v
      · exact ok.2 (List.mem_append.mpr (.inr w))
    exact List.mem_filter.mpr ⟨(List.mem_append.mp on).resolve_right (fresh_outside final _ l),r⟩
  have n := ndOdd final
  have le := Sharing.length_le n sub
  have := oddCount ls
  have := oddCount gs
  refine ⟨xeq,sub,by omega,?_⟩
  intro y
  have back : oddResults gs ⊆ oddResults ls := by
    intro x m
    apply Classical.byContradiction;intro miss
    have u := Sharing.length_le (List.nodup_cons.mpr ⟨miss,n⟩) (List.cons_subset.mpr ⟨m,sub⟩)
    rw [List.length_cons] at u;omega
  constructor
  · exact fun _ => ⟨fun i => back i,fun i => sub i⟩
  intro x m b
  obtain ⟨l,r⟩ := List.mem_filter.mp (back m)
  have v := (List.mem_append.mp (odd x l r)).resolve_right (fun z => b (List.mem_append.mpr (.inr z)))
  exact fans (List.mem_filter.mp m).1 b v (traceCount f x).1

#print axioms MC.Reverse.double
end MC.Reverse
