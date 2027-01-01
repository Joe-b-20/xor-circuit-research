import PlanAt88

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y z w : Mask}


def probe (k : Bool) := if k then stripe 6 else TwoHoles.in12
def blended (F : List Gate) (k : Bool) (g : Gate) : Prop :=
  g ∈ F ∧ extra false g ∧ val g &&& probe k ≠ 0 ∧ val g &&& probe (!k) = 0 ∧
    val g &&& stripe 4 ∈ stage F

namespace Dual

private def shape (k : Bool) (x : Mask) := x &&& probe k ≠ 0 ∧ x &&& probe (!k) = 0
private theorem row5Mask (h : x ∈ rows false) :
    x = 0x20203010 ∨ x = 0x20301020 ∨ x = 0x30102020 ∨ x = 0x10202030 := by
  rw [show rows false = ([0x20203010,0x20301020,0x30102020,0x10202030] : Word) by
    native_decide] at h
  simpa using h

private theorem sameRow4 (a : x ∈ rows false) (b : z ∈ rows false)
    (e : x &&& stripe 4 = z &&& stripe 4) : x = z := by
  have := row5Mask a
  have := row5Mask b
  unfold stripe at e
  bv_decide

private theorem dualSplit {s t : Mask} (r : z ∈ rows false) (e : z = x ^^^ y)
    (l : x ≠ z) (d : y ≠ z) (sx : shape false s) (ty : shape true t)
    (a : x &&& stripe 4 = 0 ∨ x ∈ rows false ∨ (x = s ∨ x = t) ∨ x &&& stripe 4 = x)
    (b : y &&& stripe 4 = 0 ∨ y ∈ rows false ∨ (y = s ∨ y = t) ∨ y &&& stripe 4 = y) :
    x &&& stripe 4 = 0 ∨ y &&& stripe 4 = 0 := by
  have u := a.imp_right (fun t => t.imp_left row5Mask)
  have v := b.imp_right (fun t => t.imp_left row5Mask)
  have := row5Mask r
  change s &&& TwoHoles.in12 ≠ 0 ∧ s &&& stripe 6 = 0 at sx
  change t &&& stripe 6 ≠ 0 ∧ t &&& TwoHoles.in12 = 0 at ty
  unfold TwoHoles.in12 stripe at sx ty
  unfold stripe at u v ⊢
  bv_decide

private theorem local4 (p : Valid F) (m : x ∈ stage F) (n : x &&& stripe 4 ≠ 0) :
    x &&& stripe 4 = x := by
  have d : nib 4 x ≠ 0 := by unfold stripe at n;unfold nib;bv_decide
  exact (stageInfo p.fr).2.2.1 _ m 4 (by decide) d

private theorem paidExtra (p : Valid F) : F.filter (Joint.used (stage F) 4) ⊆ F.filter (extra false) := by
  intro a m
  obtain ⟨ma,u⟩ := List.mem_filter.mp m
  obtain ⟨st,t⟩ := Bool.and_eq_true_iff.mp u
  have pure := local4 p (List.contains_iff_mem.mp st) (bne_iff_ne.mp t)
  have q : Triple.quiet (val a) := by
    unfold stripe at pure
    simp only [Triple.quiet,Triple.act,Triple.high,stripe,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq,bne_eq_false_iff_eq]
    bv_decide
  have no : val a ∉ rows false := by
    intro hit
    have := row5Mask hit
    unfold stripe at pure
    bv_decide
  exact List.mem_filter.mpr ⟨ma,Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨q,t⟩,by simpa using no⟩⟩

private theorem rowLowStage {s t : Mask} (p : Valid F)
    (reg : ∀ a ∈ F, val a ∈ rows false → Triple.quiet a.1 ∧ Triple.quiet a.2)
    (sx : shape false s) (ty : shape true t)
    (sub : ∀ g ∈ F.filter (extra false), (val g = s ∨ val g = t) ∧ val g &&& stripe 4 ∈ stage F ∨
       g ∈ F.filter (Joint.used (stage F) 4))
    (r : z ∈ rows false) : z &&& stripe 4 ∈ stage F := by
  obtain ⟨h,m,rfl⟩ := Fifth.hasGate p r
  obtain ⟨u,v⟩ := Flow.parents p m
  obtain ⟨a,b⟩ := reg _ m r
  obtain ⟨l,d⟩ := stampEarly p.ok.1 p.fr m
  have left : h.1 ≠ val h := fun w => Nat.lt_irrefl _ (w ▸ l)
  have right : h.2 ≠ val h := fun w => Nat.lt_irrefl _ (w ▸ d)
  have classify (x : Mask) (mx : x ∈ wires F) (q : Triple.quiet x)
      (n : x &&& stripe 4 ≠ 0) (o : x ∉ rows false) :
      ((x = s ∨ x = t) ∨ x &&& stripe 4 = x) ∧ x &&& stripe 4 ∈ stage F := by
    by_cases t : x ∈ stage F
    · have eq := local4 p t n
      exact ⟨.inr eq,by rw [eq];exact t⟩
    have i : x ∉ inputs := fun k => t ((stageInfo p.fr).1 k)
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mx).resolve_right i)
    have ex : e ∈ F.filter (extra false) := List.mem_filter.mpr ⟨me,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨q,bne_iff_ne.mpr n⟩,by simpa using o⟩⟩
    rcases sub e ex with ⟨eq,st⟩|k
    · exact ⟨.inl eq,st⟩
    exact (t (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp k).2).1)).elim
  have typ (x : Mask) (mx : x ∈ wires F) (q : Triple.quiet x) :
      x &&& stripe 4 = 0 ∨ x ∈ rows false ∨ (x = s ∨ x = t) ∨ x &&& stripe 4 = x := by
    by_cases n : x &&& stripe 4 = 0
    · exact .inl n
    by_cases o : x ∈ rows false
    · exact .inr (.inl o)
    exact .inr (.inr (classify _ mx q n o).1)
  have take (x : Mask) (mx : x ∈ wires F) (q : Triple.quiet x) (ne : x ≠ val h)
      (e : x &&& stripe 4 = val h &&& stripe 4) :
      val h &&& stripe 4 ∈ stage F := by
    have nz : x &&& stripe 4 ≠ 0 := by
      have := row5Mask r
      unfold stripe at e ⊢
      bv_decide
    rw [←e]
    exact (classify x mx q nz (fun j => ne (sameRow4 j r e))).2
  rcases dualSplit r (x:=h.1) (y:=h.2) rfl left right
      sx ty (typ _ u a) (typ _ v b) with t|t
  · apply take _ v b right
    unfold val;bv_decide
  apply take _ u a left
  unfold val;bv_decide


private theorem oneSet (k a : Bool) (x : a → ∃ g, blended F k g) :
    ∃ s : Mask, ∃ L : List Gate, shape k s ∧ L.Nodup ∧ L.length = (if a then 1 else 0) ∧
      ∀ g ∈ L, blended F k g ∧ val g = s := by
  cases a
  · exact ⟨probe k,[],by cases k <;> unfold shape probe <;> decide,by simp,rfl,by simp⟩
  obtain ⟨g,b⟩ := x rfl
  exact ⟨val g,[g],⟨b.2.2.1,b.2.2.2.1⟩,by simp,rfl,by simpa using b⟩

private theorem outsidePaid (p : Valid F) {k : Bool} (b : blended F k g) :
    g ∉ F.filter (Joint.used (stage F) 4) := by
  intro m
  obtain ⟨v,t⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
  have u := local4 p (List.contains_iff_mem.mp v) (bne_iff_ne.mp t)
  have nz := b.2.2.1
  unfold stripe at u
  cases k
  · change val g &&& TwoHoles.in12 ≠ 0 at nz
    unfold TwoHoles.in12 stripe at nz
    bv_decide
  change val g &&& stripe 6 ≠ 0 at nz
  unfold stripe at nz
  bv_decide

private theorem supply (p : Valid F) (a b : Bool)
    (x : a → ∃ g, blended F false g) (y : b → ∃ g, blended F true g) :
    ∃ (M : List Gate) (s t : Mask), M.Nodup ∧ M ⊆ F.filter (extra false) ∧
      M.length = Joint.paid F 4 + (if a then 1 else 0) + (if b then 1 else 0) ∧
      shape false s ∧ shape true t ∧
      ∀ g ∈ M, (val g = s ∨ val g = t) ∧ val g &&& stripe 4 ∈ stage F ∨
        g ∈ F.filter (Joint.used (stage F) 4) := by
  obtain ⟨s,L,h,d,l,u⟩ := oneSet false a x
  obtain ⟨t,R,k,e,r,v⟩ := oneSet true b y
  let G := F.filter (Joint.used (stage F) 4)
  have nd : (L ++ R).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨d,e,?_⟩
    intro i mi j mj eq
    subst j
    exact (v i mj).1.2.2.1 (u i mi).1.2.2.2.1
  refine ⟨G ++ (L ++ R),s,t,List.nodup_append.mpr
    ⟨(gatesND p.fr).filter _,nd,?_⟩,?_,?_,h,k,?_⟩
  · intro i mi j mj eq
    subst i
    rcases List.mem_append.mp mj with w|w
    · exact outsidePaid p (u _ w).1 mi
    exact outsidePaid p (v _ w).1 mi
  · intro i mi
    rcases List.mem_append.mp mi with w|w
    · exact paidExtra p w
    rcases List.mem_append.mp w with w|w
    · exact List.mem_filter.mpr ⟨(u _ w).1.1,(u _ w).1.2.1⟩
    exact List.mem_filter.mpr ⟨(v _ w).1.1,(v _ w).1.2.1⟩
  · rw [List.length_append,List.length_append,l,r,Nat.add_assoc]
    rfl
  intro i mi
  rcases List.mem_append.mp mi with w|w
  · exact .inr w
  rcases List.mem_append.mp w with w|w
  · exact .inl ⟨.inl (u _ w).2,(u _ w).1.2.2.2.2⟩
  exact .inl ⟨.inr (v _ w).2,(v _ w).1.2.2.2.2⟩

end Dual

theorem stageMix {n : Nat} (p : Valid F) (pay : n ≤ Joint.paid F 4) (_small : n ≤ 3)
    (a b : Bool) (x : a → ∃ g, blended F false g) (y : b → ∃ g, blended F true g) :
    n + (if a then 1 else 0) + (if b then 1 else 0) ≤ (F.filter (extra false)).length := by
  obtain ⟨_,_,_,d,u,l,_⟩ := Dual.supply p a b x y
  have := subLen d u
  omega

/-- Each disclosed mixed wire is an additional charge. With no other
nonstage wire, the two mixed wires cannot cancel each other's disjoint
outside projections, so all four stripe-four pairs must be paid. -/
theorem mixBound {n : Nat} (p : Valid F) (pay : n ≤ Joint.paid F 4) (small : n ≤ 3)
    (r : ∀ g ∈ F, val g ∈ rows false → Triple.quiet g.1 ∧ Triple.quiet g.2)
    (a b : Bool) (x : a → ∃ g, blended F false g) (y : b → ∃ g, blended F true g) :
    n + 1 + (if a then 1 else 0) + (if b then 1 else 0) ≤ (F.filter (extra false)).length := by
  obtain ⟨M,s,t,d,u,l,h,k,w⟩ := Dual.supply p a b x y
  have lb := subLen d u
  apply Nat.le_of_not_gt
  intro bad
  have perm := Footprint.permOfLen d u (by omega)
  let G := F.filter (Joint.used (stage F) 4)
  let A := (rows false).map (fun z => z &&& stripe 4)
  have check : A.Nodup ∧ A.length = 4 ∧
      A.all (fun x => decide (x ∉ inputs ∧ x &&& stripe 4 ≠ 0)) := by
    unfold A;native_decide
  obtain ⟨nd,len,tab⟩ := check
  have inc : A ⊆ G.map val := by
    intro x mx
    obtain ⟨no,n⟩ := of_decide_eq_true (List.all_eq_true.mp tab _ mx)
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mx
    have j := Dual.rowLowStage p r h k (fun _ i => w _ (perm.mem_iff.mpr i)) mz
    obtain ⟨a,k,e⟩ := List.mem_map.mp ((List.mem_append.mp ((stageInfo p.fr).2.1 j)).resolve_right no)
    refine List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨k,?_⟩,e⟩
    unfold Joint.used
    rw [e]
    exact Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr j,bne_iff_ne.mpr n⟩
  have t := subLen nd inc
  rw [len,List.length_map] at t
  change 4 ≤ Joint.paid F 4 at t
  omega
end MC.Cut.Strip.Fold.Triad.QuietRoutes
