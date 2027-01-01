import TwinReplay
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Twinned
variable {X Y : Mask} {g' : Gate} {a b : Nib}
open MC.Side (Reach)
theorem clearOne (p : Valid F) (ij : Triple.Pair i j) (q : Band F i j X) (n : ¬Forked F i) :
    ∃ t a H, Ready F i j t a H ∧ H.length ≤ 1 := by
  have d := district p ij q
  have num := small ij d n
  rw [q.count] at num
  obtain ⟨t,w⟩ := bitOf q.ne
  have u : Bridge.Uniform F i j X := ⟨q.pos,q.lane,q.st,q.ne,q.imports⟩
  have k (g) (m : g ∈ ends F i j) : top j t (nib 7 (val g)) (val g) = 0 := by
    obtain ⟨y,v⟩ := List.mem_filter.mp m
    have f := (of_decide_eq_true v).1
    have e : val g &&& stripe j ≠ 0 := by
      intro h
      apply f.2.2.2
      unfold erase;bv_decide
    have l := read p ij u (tailVal (List.mem_map_of_mem y)) f.2.2.1 f.1 e
    simp [top,l,w]
  match z : ends F i j with
  | [] => exact ⟨t,0,[],⟨d,n,by simp [z]⟩,by decide⟩
  | [g] =>
    refine ⟨t,nib 7 (val g),[],⟨d,n,?_⟩,by decide⟩
    intro h m
    have : h = g := List.mem_singleton.mp (z ▸ m)
    subst h
    exact .inl (k _ m)
  | [g,h] =>
    refine ⟨t,nib 7 (val g),[look i j t (nib 7 (val g)) (val h)],⟨d,n,?_⟩,by simp⟩
    intro f m
    have e : f = g ∨ f = h := by simpa [z] using m
    rcases e with rfl|rfl
    · exact .inl (k _ m)
    exact .inr List.mem_cons_self
  | _::_::_::_ => simp [z] at num

theorem nonzero (ij : Triple.Pair i j) (nz : nib i x ≠ 0) : x &&& stripe i ≠ 0 := by
  rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib stripe at * <;> bv_decide

theorem mixed (p : Valid F) (ij : Triple.Pair i j) (_w : x ∈ wires F)
    (l : uses F i x ∨ x ∈ stage F) (r : uses F j x ∨ x ∈ stage F)
    (u : x &&& stripe i ≠ 0) (v : x &&& stripe j ≠ 0) : frontier F i j x := by
  have sep : stripe i &&& stripe j = 0 := by
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have h : x ∉ stage F := by
    intro y
    have s : i ∈ positions := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have := Six.localPure p y i s u
    bv_decide
  exact ⟨l.resolve_right h,r.resolve_right h,h,by unfold erase;bv_decide⟩

theorem facts {pr : Prop} (h : bill F i j t a pr g) :
    Triple.helper g ∧ (uses F i (val g) ∨ val g ∈ stage F) ∧ nib i (val g) ≠ 0 ∧
    (frontier F i j (val g) → top j t a (val g) ≠ 0 ∧ ¬pr) := of_decide_eq_true h

theorem splitBills (p : Valid F) (ij : Triple.Pair i j) (m : g ∈ F)
    (l : bill F i j t a True g) (r : bill F j i k b False g) : False := by
  obtain ⟨_,u,x,c⟩ := facts l
  obtain ⟨_,v,y,_⟩ := facts r
  have h := mixed p ij (tailVal (List.mem_map_of_mem m)) u v (nonzero ij x) (nonzero (flip ij) y)
  exact (c h).2 True.intro

theorem avoid (p : Valid F) (ij : Triple.Pair i j)
    (h : dualPick F g) :
    ∃ k b, (∀ t a, ¬bill F i j t a True g) ∧ ¬bill F j i k b False g := by
  have l : picked F i g := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact h.2.1;exact h.2.2
  have r : picked F j g := by rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩;exact h.2.2;exact h.2.1
  obtain ⟨_,x,u⟩ := pickedFacts (ij.imp And.left And.left) l
  obtain ⟨_,y,v⟩ := pickedFacts ((flip ij).imp And.left And.left) r
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem h.1)
  have left := mixed p ij w (.inl u) (.inl v) x y
  have right := mixed p (flip ij) w (.inl v) (.inl u) y x
  obtain ⟨k,d⟩ := bitOf x
  refine ⟨k,nib 7 (val g),?_,?_⟩
  · exact fun _ _ z => ((facts z).2.2.2 left).2 True.intro
  intro z
  exact ((facts z).2.2.2 right).1 (by simp [top,d])
end Twinned
end
end MC.Cut.Strip.Fold.Triad.TwoGap
