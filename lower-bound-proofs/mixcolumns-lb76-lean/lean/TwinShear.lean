import TwinEnds
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 440000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
def top (j t : Nat) (a : Nib) (x : Mask) : Nib :=
  nib 7 x ^^^ (if (x &&& stripe j).getLsbD t then a else 0)
def look (i j t : Nat) (a : Nib) (x : Mask) : MC.Side.Val := top j t a x ++ nib i x
def bill (F : List Gate) (i j t : Nat) (a : Nib) (pr : Prop) (g : Gate) :=
  decide (Triple.helper g ∧ (uses F i (val g) ∨ val g ∈ stage F) ∧ nib i (val g) ≠ 0 ∧
    (frontier F i j (val g) → top j t a (val g) ≠ 0 ∧ ¬pr))
def list (F : List Gate) (i j t : Nat) (a : Nib) (pr : Prop) :=
  (F.filter (bill F i j t a pr)).map (fun g => look i j t a (val g))
variable {pr : Prop}

theorem lin (g : Gate) : look i j t a (val g) = look i j t a g.1 ^^^ look i j t a g.2 := by
  unfold look top val
  rw [nibXor,nibXor,BitVec.xor_append,BitVec.getLsbD_and,BitVec.getLsbD_xor,
    BitVec.getLsbD_and,BitVec.getLsbD_and]
  generalize g.1.getLsbD t = c
  generalize g.2.getLsbD t = d
  generalize (stripe j).getLsbD t = e
  cases c <;> cases d <;> cases e <;> simp <;> bv_decide

theorem off (ij : Triple.Pair i j) (q : Triple.quiet x) : look i j t a x = 0 := by
  have e := (quietView ij).mp q
  have z : x &&& stripe j = 0 := by
    have s : j ∈ positions := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    simpa using MC.Cut.extract j s x 0 ((Prod.mk.inj e).2.trans (nib0 _).symm)
  simpa [look,top,z,face] using (Prod.mk.inj e).1

theorem plain (h : x &&& stripe j = 0) : look i j t a x = face i x := by
  simp [look,top,h,face]

theorem clear (h : nib i x = 0) : look i j t a x ∈ MC.Side.base := by
  rw [look,h]
  exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _

theorem input (ij : Triple.Pair i j) (h : x ∈ inputs) : look i j t a x ∈ MC.Side.base := by
  have d : inputs.all (fun y => decide (nib i y = 0 ∨ y &&& stripe j = 0)) := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  rcases of_decide_eq_true (List.all_eq_true.mp d _ h) with q|q
  · exact clear q
  rw [plain q]
  exact faceInputs (ij.imp And.left And.left) (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem licence (ij : Triple.Pair i j) (b : look i j t a (val g) ∉ MC.Side.base)
    (l : ¬Triple.quiet g.1) (r : ¬Triple.quiet g.2)
    (d : look i j t a (val g) ∉ MC.Side.targets) :
    Triple.helper g ∧ nib i (val g) ≠ 0 := by
  have n : nib i (val g) ≠ 0 := fun h => b (clear h)
  have si := ij.imp And.left And.left
  have m : face i (val g) ∉ MC.Side.base ∨ val g &&& stripe j ≠ 0 := by
    apply or_iff_not_imp_right.mpr
    intro e; rwa [←plain (t:=t) (a:=a) (not_not.mp e)]
  have y : Triple.act (val g) := by
    rcases m with h|h
    · exact faceActive si h
    apply bne_iff_ne.mpr
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  have v : Triple.live g := by simp [Triple.live,feed,y,l,r]
  have z : ¬ Triple.terminal g := by
    intro k
    have u : nib i (val g) = 0 ∨ nib j (val g) = 0 := by
      have c := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp k).2
      have e : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
        c.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
          (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
      rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact e.symm
      exact e
    have s : j ∈ positions := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have p : val g &&& stripe j = 0 := by
      simpa using MC.Cut.extract j s (val g) 0 ((u.resolve_left n).trans (nib0 _).symm)
    rw [plain p] at b d
    exact Triple.disjoint i si k (by simp [aux,v,d,b])
  exact ⟨by simp [Triple.helper,v,z],n⟩

theorem allow (ij : Triple.Pair i j) (m : g ∈ F) (s : uses F i (val g) ∨ val g ∈ stage F)
    (n : frontier F i j (val g) → top j t a (val g) ≠ 0 ∧ ¬pr)
    {H : List MC.Side.Val}
    (l : Reach (list F i j t a pr ++ H) (look i j t a g.1))
    (r : Reach (list F i j t a pr ++ H) (look i j t a g.2)) :
    Reach (list F i j t a pr ++ H) (look i j t a (val g)) := by
  by_cases b : look i j t a (val g) ∈ MC.Side.base
  · exact .base b
  by_cases x : Triple.quiet g.1
  · rw [lin,off ij x]; simpa using r
  by_cases y : Triple.quiet g.2
  · rw [lin,off ij y]; simpa using l
  rw [lin];apply Reach.step l r;rw [←lin]
  by_cases v : look i j t a (val g) ∈ MC.Side.targets
  · exact .inl v
  obtain ⟨u,w⟩ := licence ij b x y v
  exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true
    ⟨u,s,w,n⟩⟩,rfl⟩)))
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
