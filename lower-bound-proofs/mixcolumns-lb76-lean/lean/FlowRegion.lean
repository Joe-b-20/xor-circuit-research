import FlowPaint
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

def fee (F : List Gate) (D : Region) (f : Ink) (i : Nat) (g : Gate) :=
  if D (block i) then active F f i g else true

def loss (F : List Gate) (D : Region) (f : Ink) := Lens.saving F (fee F D f)

def Tight (F : List Gate) (D : Region) := ∀ f, Legal F D f → loss F D f ≤ 2

theorem tight90 (p : Valid F) (b : routedCost F ≤ 90) : Tight F whole := by
  intro f v
  have e : fee F whole f = active F f := by funext i g;simp [whole,fee]
  rw [loss,e]
  have := price p v;omega

theorem ordinary (p : Valid F) (D : Region) : Legal F D seeAt := by
  refine ⟨?_,fun _ s _ _ m => dest s m,?_,fun g _ i _ _ _ _ _ => (Lens.linear i g).symm⟩
  · intro i s _ x m;exact List.mem_cons.mpr (baseMem p s m)
  intro i _ _ d x m _ n
  have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
  exact sameView d (by rw [(freeAt a).2.1];exact boxOut d m n)

theorem activeView (F : List Gate) (i : Nat) (g : Gate) : active F seeAt i g = (Lens.live F i g && !pass F seeAt i (val g)) := by
  apply Bool.eq_iff_iff.mpr;simp only [active,tax,Lens.live,Bool.and_eq_true];exact
    ⟨fun ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ => ⟨⟨⟨⟨b,c⟩,a⟩,d⟩,e⟩,fun ⟨⟨⟨⟨b,c⟩,a⟩,d⟩,e⟩ => ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩⟩

structure Sole (F : List Gate) (D : Region) (t : Nat) (h : Gate) : Prop where
  active : (val h).getLsbD t
  only : ∀ i g, D (block i) → Lens.entry F t i g → g = h

theorem Sole.localize (q : Sole F D t h) (a : D (block i)) : LocalPivot F t h (block i) :=
  ⟨q.active,fun _ _ e => q.only _ _ (e.symm ▸ a)⟩

def pivotInk (F : List Gate) (t : Nat) (h : Gate) (i : Nat) (x : Mask) :=
  if x ∈ stage F then x else changeAt t h i x

theorem pivotZero (q : Sole F D t h) (n : val h ∉ stage F) (a : awayAt i t) :
    pivotInk F t h i (val h) = 0 := by simp [pivotInk,n,changeAt,a,q.active]

theorem pivotLegal (p : Valid F) (q : Sole F D t h) : Legal F D (pivotInk F t h) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro _ _ _ x m;rw [pivotInk,if_pos m];exact List.mem_cons_of_mem _ m
  · intro i s _ x m;simp [pivotInk,changeOut s m]
  · intro i s a d x m u n
    simp only [pivotInk,if_neg n]
    exact Lens.agree p (q.localize a) d s m u n
  intro g m i u a nz _ _
  rw [pivotInk,if_neg (nonstage u)] at nz ⊢
  have w (x : Mask) (e : x = g.1 ∨ x = g.2) : pivotInk F t h i x = changeAt t h i x := by
    by_cases b : x ∈ stage F
    · rw [pivotInk,if_pos b,stageOperand (q.localize a) m u nz e b]
    rw [pivotInk,if_neg b]
  rw [w _ (.inl rfl), w _ (.inr rfl)]
  exact (changeXor _ _ _ _).symm

theorem movedIn {D : Region} (o : D (block i)) : D (block (place F x i)) := by
  rw [blockPlace];exact o

end
end MC.Cut.Strip.Flow
