import StrikeMatch
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}
private theorem plusCoset {V : Mask → Prop}
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b))
    (x u v : Mask) (l : V u ∨ V (u ^^^ x)) (r : V v ∨ V (v ^^^ x)) :
    V (u ^^^ v) ∨ V (u ^^^ v ^^^ x) := by
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (plus l r)
  · right;rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide];exact plus l r
  · right;rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide];exact plus l r
  left;rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide];exact plus l r

/-- Extend a subspace to cover the requested values by two cosets, always
    keeping the translating vector outside the extended subspace. -/
private theorem splitSpan {V : Mask → Prop} (L : Word) (z : V 0)
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b)) (bad : ¬V x) :
    ∃ D : Mask → Prop, (∀ y, V y → D y) ∧ (∀ {a b}, D a → D b → D (a ^^^ b)) ∧
      ¬D x ∧ ∀ y ∈ L, D y ∨ D (y ^^^ x) := by
  induction L generalizing V with
  | nil => exact ⟨V,fun _ h => h,fun h t => plus h t,bad,by simp⟩
  | cons a L ih =>
    by_cases e : V (a ^^^ x)
    · obtain ⟨D,inc,p,n,v⟩ := ih z (fun h t => plus h t) bad
      refine ⟨D,inc,fun h t => p h t,n,?_⟩
      intro y m
      rcases List.mem_cons.mp m with rfl|k
      · exact .inr (inc _ e)
      exact v _ k
    let H := fun y : Mask => V y ∨ V (y ^^^ a)
    have k : ¬H x := by
      intro t
      exact e (by rw [BitVec.xor_comm];exact t.resolve_left bad)
    obtain ⟨D,inc,p,n,v⟩ := ih (V:=H) (.inl z) (fun h t => plusCoset (fun d u => plus d u) a _ _ h t) k
    refine ⟨D,fun _ h => inc _ (.inl h),fun h t => p h t,n,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|u
    · exact .inl (inc _ (.inr (by simpa using z)))
    exact v _ u

/-- Choose a hyperplane containing V and avoiding x. This is an existence
    proof and does not enumerate any masks at evaluation time. -/
theorem split (z : V 0) (plus : ∀ {u v}, V u → V v → V (u ^^^ v)) (n : ¬V x) :
    ∃ f : Mask → Mask, (∀ u v, f (u ^^^ v) = f u ^^^ f v) ∧ f x = 0 ∧
      (∀ y, V y → f y = y) ∧ (∀ y, f y = y ∨ f y = y ^^^ x) := by
  have existsCover : ∃ W : Word, ∀ y, y ∈ W := by
    refine ⟨(List.range (2^32)).map (BitVec.ofNat 32),fun y => ?_⟩
    exact List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr y.isLt,by simp⟩
  obtain ⟨W,w⟩ := existsCover
  obtain ⟨H,inc,closed,bad,cover⟩ := splitSpan W z (fun u v => plus u v) n
  let D := fun y : Mask => H y ∨ H (y ^^^ x)
  let f := fun y : Mask => if H y then y else y ^^^ x
  have send (y) (m : H (y ^^^ x)) : f y = y ^^^ x := by
    apply if_neg
    intro d
    apply bad
    have q := closed d m
    rwa [show y ^^^ (y ^^^ x) = x by bv_decide] at q
  have add (u v) (l : D u) (r : D v) : f (u ^^^ v) = f u ^^^ f v := by
    have fix (i) (z : H i) : f i = i := if_pos z
    rcases l with l|l <;> rcases r with r|r
    · rw [fix _ l,fix _ r,fix _ (closed l r)]
    · rw [fix _ l,send _ r,send _ (by rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide]
                                      exact closed l r)];bv_decide
    · rw [send _ l,fix _ r,send _ (by rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide]
                                      exact closed l r)];bv_decide
    rw [send _ l,send _ r,fix _ (by rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide]
                                    exact closed l r)];bv_decide
  refine ⟨f,fun u v => add u v (cover _ (w _)) (cover _ (w _)),by simp [f,bad],
    fun y a => if_pos (inc y a),?_⟩
  intro y
  unfold f
  split <;> simp

/-- Any attempt to separate x from a subspace containing the targets must
    expose at least one distinct obstruction per matched pair. -/
theorem robust (p : Minimum F) (z : V 0)
    (plus : ∀ {u v}, V u → V v → V (u ^^^ v))
    (goals : ∀ y, target B y → V y)
    (v : x ∈ free F B) (m : Match F B x L)
    (n : ¬V x) (exceptions : ∀ y, port F B y → y ^^^ x ∉ free F B → ¬V y → y ∈ D) :
    L.length ≤ D.length := by
  obtain ⟨f,lin,zero,stay,move⟩ := split z (fun a b => plus a b) n
  let T := Spill.missingImages F B f
  have missing (a) (h : a ∈ T) :
      ∃ y ∈ D, y ∈ free F B ∧ y ^^^ x = a := by
    obtain ⟨q,u⟩ := ((newSpec _ _).2.1 _).mp h
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp q
    have k : port F B y := of_decide_eq_true (List.mem_filter.mp t).2
    have ne : f y ≠ y := fun e => u (by rw [e];exact k.1)
    have r := (move y).resolve_left ne
    exact ⟨y,exceptions _ k (by rw [←r];exact u) (fun h => ne (stay y h)),k.1,r.symm⟩
  have le : T.length ≤ D.length := by
    suffices T.length ≤ (D.map (fun y => y ^^^ x)).length by simpa
    apply subLen (newSpec _ _).1
    intro a h
    obtain ⟨y,k,_,e⟩ := missing _ h
    exact List.mem_map.mpr ⟨y,k,e⟩
  have buy (a) (h : a ∈ T) : ∃ u ∈ free F B, ∃ w ∈ free F B, u ^^^ w = a := by
    obtain ⟨y,_,t,e⟩ := missing _ h
    exact ⟨y,t,x,v,e⟩
  obtain ⟨J,ok,e⟩ := Spill.oneStep buy
  have on (a) (h : port F B a) : f a ∈ J.map val ++ free F B := by
    rw [e]
    by_cases b : f a ∈ free F B
    · exact List.mem_append.mpr (.inr b)
    exact List.mem_append.mpr (.inl (((newSpec _ _).2.1 _).mpr
      ⟨List.mem_map_of_mem (List.mem_filter.mpr ⟨h.1,decide_eq_true h⟩),b⟩))
  have bound := matchCharge p (fun _ _ => lin _ _) (fun _ t => stay _ (goals _ t))
    ok on zero (fun y => by rw [lin,zero];simp) m
  rw [←e,List.length_map] at le
  exact Nat.le_trans bound le

theorem deletion (p : Minimum F)
    (v : x ∈ free F B) (m : Match F B x L) (d : D.length < L.length)
    (others : ∀ y, port F B y → y ^^^ x ∉ free F B → y ∉ D → y ∈ sums W)
    (goals : ∀ y, target B y → y ∈ sums W) : x ∈ sums W := by
  apply Classical.byContradiction
  intro n
  exact (Nat.not_le_of_gt d) (robust p (Innovations.zero W)
    (fun a b => Innovations.add a b) goals v m n (fun y h t k =>
      Classical.byContradiction (fun z => k (others y h t z))))

theorem readerDeletion (p : Minimum F)
    (v : x ∈ free F B) (d : D.length < (Spill.readers F B x).length)
    (others : ∀ y, port F B y → y ^^^ x ∉ free F B → y ∉ D → y ∈ sums W)
    (goals : ∀ y, target B y → y ∈ sums W) : x ∈ sums W :=
  deletion p v (readerMatch p B x) d others goals

end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
