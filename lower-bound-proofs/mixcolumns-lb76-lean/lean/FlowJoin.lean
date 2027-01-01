import FlowRank
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

def splice (f : Nat → Ink) : Ink := fun i => f (block i) i

theorem passSplice (F : List Gate) (f : Nat → Ink) (i : Nat) (x : Mask) :
    pass F (splice f) i x = pass F (f (block i)) i x := by
  by_cases d : dropHigh i
  · simp only [pass,splice,blockEq d]
  simp [pass,d]

theorem paste {f : Nat → Ink} (h : ∀ r, Legal F (atBlock r) (f r)) :
    Legal F whole (splice f) := by
  refine ⟨fun i s _ => (h _).start i s rfl,fun i s _ => (h _).finish i s rfl,?_,
    ?_⟩
  case refine_2 =>
    intro g m i u _
    rw [passSplice]
    exact (h _).equation g m i u rfl
  intro i s _ d x b u n
  simp only [splice,blockEq d]
  exact (h _).handoff i s rfl d x b u n

theorem splitLoss (F : List Gate) (f : Nat → Ink) (r : Nat) :
    loss F (atBlock r) (f r) =
    (((slots F).filter fun w => !(active F (splice f) w.1 w.2)).filter fun w => block w.1 == r).length := by
  rw [loss,Lens.saving,List.filter_filter]
  congr 1;apply List.filter_congr
  intro w _
  by_cases a : block w.1 = r
  · simp [passSplice,splice,active,tax,fee,atBlock,a]
  simp [fee,atBlock,a]

theorem sumLoss (F : List Gate) (f : Nat → Ink) :
    (blocks.map fun r => loss F (atBlock r) (f r)).sum ≤ Lens.saving F (active F (splice f)) := by
  have eq : (fun r => loss F (atBlock r) (f r)) =
      (fun r => (((slots F).filter fun w => !(active F (splice f) w.1 w.2)).filter fun w => block w.1 == r).length) :=
    funext (splitLoss F f)
  rw [eq,Lens.saving]
  generalize (slots F).filter _ = S
  have distribute (T : List Nat) (x : Nat × Gate) (Y : List (Nat × Gate)) :
      (T.map fun r => ((x::Y).filter fun w => block w.1 == r).length).sum =
      (T.filter fun r => block x.1 == r).length +
      (T.map fun r => (Y.filter fun w => block w.1 == r).length).sum := by
    induction T with
    | nil => simp
    | cons r T ih =>
      rw [List.map_cons,List.sum_cons,List.filter_cons,ih,List.map_cons,List.sum_cons,List.filter_cons]
      cases block x.1 == r <;> simp <;> omega
  induction S with
  | nil => simp [blocks]
  | cons a S ih =>
    have b : (blocks.filter fun r => block a.1 == r).length ≤ 1 := by
      apply rare ((show blocks.Nodup by decide).filter _)
      intro i m j n l
      have e := beq_iff_eq.mp (List.mem_filter.mp m).2
      have f := beq_iff_eq.mp (List.mem_filter.mp n).2
      omega
    rw [distribute,List.length_cons];omega


def Earns (F : List Gate) (r n : Nat) :=
  ∃ f, Legal F (atBlock r) f ∧ n ≤ loss F (atBlock r) f

theorem additive (p : Valid F) (d : Nat → Nat) (h : ∀ r, Earns F r (d r)) :
    88 + (blocks.map d).sum ≤ routedCost F := by
  let f := fun r => Classical.choose (h r)
  have y (r) : Legal F (atBlock r) (f r) ∧ d r ≤ loss F (atBlock r) (f r) :=
    Classical.choose_spec (h r)
  have b := price p (paste (f:=f) fun r => (y r).1)
  have c := sumLoss F f
  have a (L : List Nat) : (L.map d).sum ≤ (L.map fun r => loss F (atBlock r) (f r)).sum := by
    induction L with
    | nil => simp
    | cons r L ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
      exact Nat.add_le_add (y r).2 ih
  have := a blocks;omega

theorem countMono {α} {P Q : α → Bool} {S : List α} (e : ∀ x, P x → Q x) :
    (S.filter P).length ≤ (S.filter Q).length := by
  induction S with
  | nil => exact Nat.le_refl _
  | cons x S ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases v : P x
    · rw [if_pos v,if_pos (e x v),List.length_cons,List.length_cons];omega
    rw [if_neg v];split
    · rw [List.length_cons];omega
    exact ih

theorem projection (F : List Gate) (r : Nat) : lostIn F r none ≤ loss F (atBlock r) seeAt := by
  unfold loss Lens.saving lostIn
  apply countMono
  intro w e
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp e
  have a := beq_iff_eq.mp l
  have n : ¬Lens.live F w.1 w.2 := by simpa [Lens.pay] using u
  simp [fee,atBlock,a,activeView,n]

theorem superTwo (p : Valid F) (l : crosses F r) : Earns F r 2 := by
  by_cases v : Tight F (atBlock r)
  · obtain ⟨t,i,h,e,y,a⟩ := originIn p l
    obtain ⟨j,k,d,b⟩ := pair p v a e y
    refine ⟨_,ordinary p _,?_⟩
    apply Nat.le_trans _ (projection F r)
    exact twoSlots d.left d.lused (lostEntry p e) d.right d.rused (lostEntry p b) d.diff d.oi d.oj
  unfold Tight at v
  obtain ⟨f,h⟩ := Classical.not_forall.mp v
  obtain ⟨q,z⟩ := Classical.not_imp.mp h
  exact ⟨f,q,by omega⟩

/-- A block that has no three-charge saving must use just one outside
stage value, with exactly two entry charges. -/
structure Channel (F : List Gate) (D : Region) (T : Mask) (i : Nat) (h : Gate)
    (j : Nat) (k : Gate) : Prop where
  base : T ∈ stage F
  nz : T ≠ 0
  ports : Pair F D i h j k
  left : incoming F i h = T
  right : incoming F j k = T
  narrow : Narrow F D T

def Single (F : List Gate) (D : Region) := ∃ T i h j k, Channel F D T i h j k

theorem channel (p : Valid F) {D : Region} (v : Tight F D) (a : D r) (l : crosses F r) :
    Single F D := by
  obtain ⟨t,i,h,e,y,u⟩ := originIn p l
  obtain ⟨j,k,d,_⟩ := pair p v (u.symm ▸ a) e y
  obtain ⟨n,w⟩ := oneMask p v d e
  exact ⟨_,_,_,_,_,w,n,d,rfl,(sameIn p v d).symm,narrow p v d rfl w⟩

theorem third (p : Valid F) (l : crosses F r) (v : ¬Single F (atBlock r)) : Earns F r 3 := by
  have h : ¬Tight F (atBlock r) := fun z => v (channel p z rfl l)
  unfold Tight at h
  obtain ⟨f,h⟩ := Classical.not_forall.mp h
  obtain ⟨q,z⟩ := Classical.not_imp.mp h
  exact ⟨f,q,by omega⟩

#print axioms additive
#print axioms third

end
end MC.Cut.Strip.Flow
