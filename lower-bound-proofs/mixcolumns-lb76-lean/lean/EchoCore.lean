import TrailBoundary
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

/-- When b x holds, x has an alternative form T XOR y with y initially
available. All such gates are programmable independently. -/
def Choices (I : Word) (T : Mask) (b : Mask → Bool) :=
  T ∈ I ∧ ∀ x, b x → x ∉ I ∧ x ^^^ T ∈ I

def movedBy (T : Mask) (f : Mask → Bool) (x : Mask) :=
  if f x then x ^^^ T else x

def clash (f : Mask → Bool) (g : Gate) := f (val g) != (f g.1 ^^ f g.2)
def saved (b f : Mask → Bool) (g : Gate) := b (val g) && f (val g)
def extra (I : Word) (b f : Mask → Bool) (g : Gate) :=
  !I.contains (val g) && !b (val g) && clash f g

def edit (I : Word) (T : Mask) (b f : Mask → Bool) (g : Gate) : List Gate :=
  let z := val g
  let u := (movedBy T f g.1, movedBy T f g.2)
  if z ∈ I then []
  else if b z then (if f z then [] else [(z ^^^ T,T)])
  else if clash f g then [(val u,T),u] else [u]

def rewriteRun (I : Word) (T : Mask) (b f : Mask → Bool) (G : List Gate) :=
  G.flatMap (edit I T b f)

theorem eval (g : Gate) (T : Mask) (f : Mask → Bool) :
    let z := val (movedBy T f g.1,movedBy T f g.2)
    (if clash f g then z ^^^ T else z) = movedBy T f (val g) := by
  simp only [clash,movedBy]
  cases f (val g) <;> cases f g.1 <;> cases f g.2 <;> simp [val] <;> bv_decide

theorem one (c : Choices I T b) (e : ∀ x ∈ I, f x = false)
    (a : I ⊆ J) (l : movedBy T f g.1 ∈ J) (r : movedBy T f g.2 ∈ J) :
    containsAll J (edit I T b f g) ∧
    movedBy T f (val g) ∈ (edit I T b f g).map val ++ J := by
  have t := a c.1
  by_cases z : val g ∈ I
  · simp only [edit,if_pos z,movedBy,e _ z,Bool.false_eq_true,↓reduceIte]
    exact ⟨True.intro,a z⟩
  simp only [edit,if_neg z]
  by_cases d : b (val g)
  · have w := a (c.2 _ d).2
    rw [if_pos d];split
    next y => exact ⟨True.intro,by rw [movedBy,if_pos y];exact w⟩
    next y =>
      refine ⟨⟨w,t,True.intro⟩,List.mem_cons.mpr (.inl ?_)⟩
      rw [movedBy,if_neg y];simp [val];bv_decide
  rw [if_neg d]
  have v := eval g T f
  dsimp only at v
  by_cases y : clash f g
  · rw [if_pos y] at v ⊢
    exact ⟨⟨List.mem_cons_self,List.mem_cons_of_mem _ t,l,r,True.intro⟩,List.mem_cons.mpr (.inl v.symm)⟩
  rw [if_neg y] at v ⊢
  exact ⟨⟨l,r,True.intro⟩,List.mem_cons.mpr (.inl v.symm)⟩

theorem replay {K : Word} (c : Choices I T b) (e : ∀ x ∈ I, f x = false)
    (a : I ⊆ J) (v : ∀ x ∈ K, movedBy T f x ∈ J) (w : containsAll K G) :
    containsAll J (rewriteRun I T b f G) ∧
    ∀ x ∈ G.map val ++ K, movedBy T f x ∈ (rewriteRun I T b f G).map val ++ J := by
  induction G with
  | nil => exact ⟨True.intro,v⟩
  | cons g G ih =>
    obtain ⟨k,s⟩ := ih w.2.2
    have y : I ⊆ (rewriteRun I T b f G).map val ++ J := fun _ m => List.mem_append_right _ (a m)
    obtain ⟨u,l⟩ := one c e y (s _ w.1) (s _ w.2.1)
    rw [show rewriteRun I T b f (g::G) = edit I T b f g ++ rewriteRun I T b f G from List.flatMap_cons]
    refine ⟨Supply.appendRun k u,?_⟩
    intro x m
    rw [List.map_append,List.append_assoc]
    rcases List.mem_cons.mp m with rfl|m
    · exact l
    exact List.mem_append_right _ (s x m)

end
end MC.Cut.Strip.Echo
