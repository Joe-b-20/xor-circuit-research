import FreeReach
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open Classical
set_option maxHeartbeats 3000000
noncomputable section
variable {x y z : Nib} {L K : List Nib}

def nibSums : List Nib → List Nib
  | [] => [0]
  | v :: vs => let W := nibSums vs; W ++ W.map (v ^^^ ·)

theorem nibZero (L : List Nib) : 0 ∈ nibSums L := by
  induction L with
  | nil => simp [nibSums]
  | cons v L ih => exact List.mem_append.mpr (.inl ih)

theorem nibIncl (m : x ∈ L) : x ∈ nibSums L := by
  induction L with
  | nil => contradiction
  | cons v L ih =>
    rcases List.mem_cons.mp m with rfl|t
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨0,nibZero _,by simp⟩))
    exact List.mem_append.mpr (.inl (ih t))

theorem nibAdd (m : x ∈ nibSums L) (n : y ∈ nibSums L) : x ^^^ y ∈ nibSums L := by
  induction L generalizing x y with
  | nil => simp [nibSums] at *;simp [m,n]
  | cons v L ih =>
    rw [nibSums] at m n ⊢
    apply List.mem_append.mpr
    rcases List.mem_append.mp m with m|m <;> rcases List.mem_append.mp n with n|n
    · exact .inl (ih m n)
    · obtain ⟨b,h,rfl⟩ := List.mem_map.mp n
      exact .inr (List.mem_map.mpr ⟨_,ih m h,by bv_decide⟩)
    · obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
      exact .inr (List.mem_map.mpr ⟨_,ih t n,by bv_decide⟩)
    obtain ⟨a,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp n
    rw [show v ^^^ a ^^^ (v ^^^ b) = a ^^^ b by bv_decide]
    exact .inl (ih t h)

theorem nibClosure (s : L ⊆ nibSums K) : nibSums L ⊆ nibSums K := by
  induction L with
  | nil =>
    intro x m
    have e : x = 0 := by simpa [nibSums] using m
    rw [e];exact nibZero _
  | cons a L ih =>
    obtain ⟨m,k⟩ := List.cons_subset.mp s
    intro y t
    rcases List.mem_append.mp t with v|v
    · exact ih k v
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp v
    exact nibAdd m (ih k h)

theorem independentConsNib : (nibSums (x :: L)).Nodup ↔
    x ∉ nibSums L ∧ (nibSums L).Nodup := by
  rw [nibSums]
  constructor
  · intro q
    obtain ⟨nd,_,s⟩ := List.pairwise_append.mp q
    exact ⟨fun t => s x t x (List.mem_map.mpr ⟨0,nibZero _,by simp⟩) rfl,nd⟩
  rintro ⟨t,n⟩
  refine List.pairwise_append.mpr ⟨n,List.pairwise_map.mpr ?_,?_⟩
  · apply List.Pairwise.imp _ n
    intro a b ne e;apply ne;bv_decide
  intro a m b q e
  obtain ⟨z,r,rfl⟩ := List.mem_map.mp q
  apply t;rw [show x = a ^^^ z by bv_decide];exact nibAdd m r

theorem basisNib {α : Type} (L : List α) (u : α → Nib) :
    ∃ K : List α, K.Sublist L ∧ (nibSums (K.map u)).Nodup ∧ L.map u ⊆ nibSums (K.map u) := by
  induction L with
  | nil => exact ⟨[],.slnil,by simp [nibSums],by simp⟩
  | cons a L ih =>
    obtain ⟨K,v,n,s⟩ := ih
    by_cases t : u a ∈ nibSums (K.map u)
    · exact ⟨K,v.cons _,n,by rw [List.map_cons];exact List.cons_subset.mpr ⟨t,s⟩⟩
    refine ⟨a::K,v.cons₂ _,?_,?_⟩
    · rw [List.map_cons];exact independentConsNib.mpr ⟨t,n⟩
    rw [List.map_cons,List.map_cons]
    exact List.cons_subset.mpr ⟨nibIncl List.mem_cons_self,fun _ m => List.mem_append.mpr (.inl (s m))⟩
private theorem plusCoset {V : Nib → Prop}
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b))
    (x u v : Nib) (l : V u ∨ V (u ^^^ x)) (r : V v ∨ V (v ^^^ x)) :
    V (u ^^^ v) ∨ V (u ^^^ v ^^^ x) := by
  rcases l with l|l <;> rcases r with r|r
  · exact .inl (plus l r)
  · right;rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide];exact plus l r
  · right;rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide];exact plus l r
  left;rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide];exact plus l r

/-- Extend a subspace to cover the requested values by two cosets, always
    keeping the translating vector outside the extended subspace. -/
private theorem splitSpan {V : Nib → Prop} (L : List Nib) (z : V 0)
    (plus : ∀ {a b}, V a → V b → V (a ^^^ b)) (bad : ¬V x) :
    ∃ D : Nib → Prop, (∀ y, V y → D y) ∧ (∀ {a b}, D a → D b → D (a ^^^ b)) ∧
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
    let H := fun y : Nib => V y ∨ V (y ^^^ a)
    have k : ¬H x := by
      intro t
      exact e (by rw [BitVec.xor_comm];exact t.resolve_left bad)
    obtain ⟨D,inc,p,n,v⟩ := ih (V:=H) (.inl z) (fun h t => plusCoset (fun d u => plus d u) a _ _ h t) k
    refine ⟨D,fun _ h => inc _ (.inl h),fun h t => p h t,n,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl|u
    · exact .inl (inc _ (.inr (by simpa using z)))
    exact v _ u

private theorem adjustNib (n : x ∉ nibSums L) (t : Nib) :
    ∃ a : Nib → Nib, (a 0 = 0 ∧ ∀ u v, a (u ^^^ v) = a u ^^^ a v) ∧
      a x = t ∧ ∀ y ∈ nibSums L, a y = 0 := by
  let W := (List.range 16).map (BitVec.ofNat 4)
  obtain ⟨D,s,c,b,h⟩ := splitSpan W (nibZero L) (fun p q => nibAdd p q) n
  let a := fun y : Nib => if D y then (0:Nib) else t
  have e (y : Nib) (r : D (y ^^^ x)) : a y = t := by
    apply if_neg
    intro j
    have z := c j r
    rw [show y ^^^ (y ^^^ x) = x by bv_decide] at z
    exact b z
  have d (y : Nib) (r : D y) : a y = 0 := if_pos r
  have k (y : Nib) : D y ∨ D (y ^^^ x) :=
    h _ (List.mem_map.mpr ⟨y.toNat,List.mem_range.mpr y.isLt,by simp⟩)
  refine ⟨a,⟨d _ (s _ (nibZero _)),?_⟩,if_neg b,fun _ z => d _ (s _ z)⟩
  intro u v
  rcases k u with i|i <;> rcases k v with j|j
  · rw [d _ i,d _ j,d _ (c i j)];simp
  · rw [d _ i,e _ j,e _ (by rw [show u ^^^ v ^^^ x = u ^^^ (v ^^^ x) by bv_decide];
                             exact c i j)];simp
  · rw [e _ i,d _ j,e _ (by rw [show u ^^^ v ^^^ x = (u ^^^ x) ^^^ v by bv_decide];
                             exact c i j)];simp
  rw [e _ i,e _ j,d _ (by rw [show u ^^^ v = (u ^^^ x) ^^^ (v ^^^ x) by bv_decide];
                          exact c i j)];simp

/-- Arbitrary assignments on independent nibble labels extend linearly. -/
theorem fitNib {α : Type} (L : List α) (u h : α → Nib)
    (indep : (nibSums (L.map u)).Nodup) :
    ∃ f : Nib → Nib, (f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y) ∧
      ∀ a ∈ L, f (u a) = h a := by
  induction L with
  | nil => exact ⟨fun _ => 0,⟨rfl,by simp⟩,by simp⟩
  | cons a L ih =>
    rw [List.map_cons,independentConsNib] at indep
    obtain ⟨f,⟨z,lin⟩,w⟩ := ih indep.2
    obtain ⟨g,⟨i,j⟩,k,l⟩ := adjustNib indep.1 (h a ^^^ f (u a))
    refine ⟨fun y => f y ^^^ g y,⟨by dsimp only;rw [z,i];simp,?_⟩,?_⟩
    · intro y v
      dsimp only;rw [lin,j];bv_decide
    intro b m
    dsimp only
    rcases List.mem_cons.mp m with rfl|t
    · rw [k];bv_decide
    rw [w _ t,l _ (nibIncl (List.mem_map_of_mem t))];simp
end
end MC.Cut.Strip.Fold.Triad.TwoGap
