import DropSpan
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {i : Nat} {x y : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {M : List (Nat × Mask)}

/-- G is the part of the program already executed. The equality test takes
    place in the quotient by the chosen span. A global representative can
    be reused everywhere. A local representative needs a use at position i. -/
def earlier (F : List Gate) (M : List (Nat × Mask)) (G : List Gate) (x : Mask) (i : Nat) :=
  ∃ y ∈ wires G, Spanned M (x ^^^ y) ∧ (clearCone F M y ∨ usedAt F i y)

def sharedEarlier (F : List Gate) (M : List (Nat × Mask)) (G : List Gate) (x : Mask) :=
  ∃ y ∈ wires G, Spanned M (x ^^^ y) ∧ clearCone F M y

def freshCopies (F : List Gate) (M : List (Nat × Mask)) (G : List Gate) (x : Mask) :=
  (copies F M x).filter fun i => decide (¬earlier F M G x i)

def newCost (F : List Gate) (M : List (Nat × Mask)) (G : List Gate) (g : Gate) :=
  if val g ∈ stage F ∨ removedBy F M g ∨ sharedEarlier F M G (val g) then 0
  else if clearCone F M (val g) then 1 else (freshCopies F M G (val g)).length

def reuseCost (F : List Gate) (M : List (Nat × Mask)) : List Gate → Nat
  | [] => 0
  | g :: G => reuseCost F M G + newCost F M G g

theorem cosetEq (l : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0)
    (e : Spanned M (x ^^^ y)) : ρ x = ρ y := by
  have h := nullSpan l kill e
  rw [l.linear] at h;bv_decide

theorem reuseStep (p : Valid F) (lin : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0)
    (b : Build [] P) (im : Images F P ρ) (m : g ∈ F)
    (l : Ready F ρ (clearCone F M) P g.1) (h : Ready F ρ (clearCone F M) P g.2)
    (done : ∀ x ∈ wires G, Ready F ρ (clearCone F M) P x) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ Ready F ρ (clearCone F M) Q (val g) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + newCost F M G g := by
  have pay := localStep p lin (publicCone lin kill) b im m l h
  have easy (v : debit F ρ (clearCone F M) g ≤ newCost F M G g) :
      ∃ Q, Build [] Q ∧ Extends P Q ∧ Ready F ρ (clearCone F M) Q (val g) ∧
        Bundle.totalCost Q ≤ Bundle.totalCost P + newCost F M G g := by
    obtain ⟨Q,c,u,y,w⟩ := pay;exact ⟨Q,c,u,y,by omega⟩
  by_cases free : stocked F ρ (val g) ∨ freeMap F ρ g
  · exact easy (by rw [debit,if_pos free];omega)
  have ns : val g ∉ stage F := fun a => free (.inl (.inr ⟨_,a,rfl⟩))
  have nr : ¬removedBy F M g := fun z => free (of_decide_eq_true (counted lin kill z)).2
  by_cases sh : sharedEarlier F M G (val g)
  · obtain ⟨y,a,z,v⟩ := sh
    have topv := (done _ a).base v
    rw [← cosetEq lin kill z] at topv
    exact ⟨P,b,stays _,supplyTop topv,by omega⟩
  by_cases pub : clearCone F M (val g)
  · exact easy (by simp [debit,newCost,free,ns,nr,sh,pub])
  have loc (i) (s : i ∈ positions) (u : usedAt F i (val g)) :
      ρ g.1 ∈ Bundle.stock P i ∧ ρ g.2 ∈ Bundle.stock P i :=
    ⟨l.loc _ s (p.closed _ m _ s u).1,h.loc _ s (p.closed _ m _ s u).2⟩
  have mem (i) (t : i ∈ freshCopies F M G (val g)) : i ∈ positions ∧ usedAt F i (val g) := by
    obtain ⟨a,d⟩ := List.mem_filter.mp (List.mem_filter.mp t).1
    exact ⟨a,(of_decide_eq_true d).1⟩
  obtain ⟨Q,c,e,z,n⟩ := repeatLocal (x:=ρ g.1) (y:=ρ g.2)
    (L:=freshCopies F M G (val g)) b
    (fun _ u => (mem _ u).1)
    (fun _ u => (loc _ (mem _ u).1 (mem _ u).2).1)
    (fun _ u => (loc _ (mem _ u).1 (mem _ u).2).2)
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := lin.linear _ _
  rw [←eq] at z
  have get (j) (a : j ∈ copies F M (val g)) : ρ (val g) ∈ Bundle.stock Q j := by
    by_cases old : earlier F M G (val g) j
    · obtain ⟨y,v,o,u⟩ := old
      rw [cosetEq lin kill o]
      have use := u.resolve_left (fun f => sh ⟨y,v,o,f⟩)
      exact e.store j ((done y v).loc j (List.mem_filter.mp a).1 use)
    exact z j (List.mem_filter.mpr ⟨a,decide_eq_true old⟩)
  refine ⟨Q,c,e,⟨fun a => (pub a).elim,?_⟩,by simpa [newCost,ns,nr,sh,pub] using n⟩
  intro j s u
  by_cases w : dropHigh j ∧ usedAt F (j-1) (val g) ∧ cut M (val g) j
  · obtain ⟨d,v,k⟩ := w
    have prev := prevPlain d
    have y := get (j-1) (List.mem_filter.mpr ⟨prev.2,decide_eq_true ⟨v,fun f => prev.1 f.1⟩⟩)
    have zero := nullSpan lin kill k
    rw [slice lin s] at zero
    exact List.mem_append_right _ (borrowStock Q d y zero)
  exact get j (List.mem_filter.mpr ⟨s,decide_eq_true ⟨u,w⟩⟩)

theorem reuseRun (p : Valid F) (lin : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0)
    (b : Build [] P) (im : Images F P ρ) (wf : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (∀ x ∈ wires G, Ready F ρ (clearCone F M) Q x) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + reuseCost F M G := by
  induction G with
  | nil =>
    exact ⟨P,b,List.Subset.refl _,fun _ m => supplyTop (im _ ((stageInfo p.fr).1 m)),by simp [reuseCost]⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp wf
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,inc,h,d⟩ := ih o sb
    obtain ⟨Q,w,e,y,fee⟩ := reuseStep p lin kill c (fun _ h => inc (im _ h)) m (h _ u) (h _ v) h
    refine ⟨Q,w,List.Subset.trans inc e.base,?_,by rw [reuseCost];omega⟩
    intro x f;rcases List.mem_cons.mp f with rfl|f
    · exact y
    exact (h _ f).more e

theorem reuseBound (floor : Floor88) (p : Valid F) (r : Roster F M) :
    88 ≤ kept F + reuseCost F M F + 5*M.length := by
  obtain ⟨ρ,d,k⟩ := r.batch p
  obtain ⟨P,b,im,fix,c⟩ := d.ready p
  obtain ⟨Q,t,e,h,cost⟩ := reuseRun p d.lin k b im p.ok.1 (List.Subset.refl _)
  have paid : Paid Q ρ := by
    intro i a x m
    exact (h _ (p.ok.2 _ (RankEdit.over i a m))).loc _ a (selected m)
  obtain ⟨S,u,z⟩ := fix Q t e paid
  have := floor u;omega

/-- Removing duplicate copies cannot weaken the earlier span test. -/
theorem dominates (F : List Gate) (M : List (Nat × Mask)) :
    kept F + reuseCost F M F + (F.filter (removedBy F M)).length ≤ F.length + extraTotal F M := by
  suffices ∀ G : List Gate, (G.filter (fun g => (stage F).contains (val g))).length +
      reuseCost F M G + (G.filter (removedBy F M)).length ≤
      G.length + (G.map (extraBy F M)).sum from this F
  intro G
  induction G with
  | nil => simp [reuseCost]
  | cons g G ih =>
    have cap : (freshCopies F M G (val g)).length ≤ (copies F M (val g)).length :=
      List.length_filter_le _ _
    rw [List.filter_cons,List.filter_cons,reuseCost,List.length_cons,List.map_cons,List.sum_cons]
    by_cases s : val g ∈ stage F
    · have no : ¬removedBy F M g := fun h => (of_decide_eq_true h).1 s
      rw [if_pos (List.contains_iff_mem.mpr s),if_neg no,List.length_cons]
      have := show newCost F M G g = 0 from if_pos (.inl s)
      omega
    rw [if_neg (mt List.contains_iff_mem.mp s)]
    by_cases d : removedBy F M g
    · rw [if_pos d,List.length_cons]
      have := show newCost F M G g = 0 from if_pos (.inr (.inl d))
      omega
    rw [if_neg d]
    have fee : newCost F M G g ≤ 1 + extraBy F M g := by
      by_cases t : clearCone F M (val g)
      · simp [newCost,s,d,t];split <;> omega
      simp [newCost,extraBy,s,d,t];split <;> omega
    omega

end
end MC.Cut.Strip.Fold.Triad.Drop
