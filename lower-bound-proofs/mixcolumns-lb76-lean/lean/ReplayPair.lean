import ReplayPrices
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

/-- There is no nontrivial original stage mask on this stripe. -/
def Bare (F : List Gate) (i : Nat) :=
  ∀ x ∈ stage F, x &&& stripe i = x → x ∈ (0:Mask)::inputs

theorem maxPrice (p : Valid F) (s : i ∈ positions) (h : x &&& stripe i = x)
    (a : ¬CanBuy F x 2) : x = stripe i ∧ Bare F i := by
  have e : x = stripe i := Classical.byContradiction fun n => a ((basicBuy p s h).2 n)
  subst x
  exact ⟨rfl,fun y m k => Classical.byContradiction fun u => a (fullBuy p s k m u)⟩

structure PairCase (F : List Gate) (T : Mask) (r : Nat) (x y : Mask) (i j : Nat) : Prop where
  shape : limits F T = [x,y]
  first : i ∈ positions
  second : j ∈ positions
  separate : i ≠ j
  left : x &&& stripe i = x
  right : y &&& stripe j = y
  window : ∀ t, T.getLsbD t → splitWindows r t
  price : ∀ a b, CanBuy F x a → CanBuy F y b →
    88 + Routes.absent F ≤ F.length + (a+b)

theorem strictPair (q : Exact F T r) (l : TreeLaw F T h k)
    (d : F.length < 85 + Routes.absent F) :
    ∃ x y i j, PairCase F T r x y i j := by
  have a := Routes.balance F
  have v : 4 < repeats F := by
    by_cases n : 0 < repeats F
    · have := Lens.ninety q.valid n;omega
    have := Routes.route88 q.valid;omega
  have w (t) (z : T.getLsbD t) : splitWindows r t :=
    Classical.byContradiction fun n => Nat.not_le_of_lt d (onlyThree q l z n)
  have n : ¬Together (limits F T) :=
    fun u => Nat.not_le_of_lt d (sameStripe85 q l u)
  have y := atMostTwo q l
  have z := byTips q v
  have b : 2 ≤ (limits F T).length := by rw [limits,List.length_map];omega
  obtain ⟨x,y,e⟩ : ∃ x y, limits F T = [x,y] := by
    generalize limits F T = S at b y ⊢
    match S with
    | [] => simp at b
    | [_] => simp at b
    | [x,y] => exact ⟨x,y,rfl⟩
    | _::_::_::_ => simp at y
  obtain ⟨i,s,hx⟩ := laneWitness (allPure q v x (by simp [e]))
  obtain ⟨j,t,hy⟩ := laneWitness (allPure q v y (by simp [e]))
  refine ⟨x,y,i,j,e,s,t,?_,hx,hy,w,fun _ _ => twoPrices q e⟩
  intro u;subst j
  apply n;refine ⟨i,s,?_⟩
  rw [e];simp [hx,hy]

theorem PairCase.at82 (a : PairCase F T r x y i j) (p : Valid F)
    (h : F.length ≤ 82 + Routes.absent F) :
    (x = stripe i ∧ Bare F i) ∧ (y = stripe j ∧ Bare F j) := by
  have u := (basicBuy p a.first a.left).1
  have v := (basicBuy p a.second a.right).1
  apply And.intro
  · apply maxPrice p a.first a.left
    intro k;have := a.price _ _ k v;omega
  apply maxPrice p a.second a.right
  intro k;have := a.price _ _ u k;omega

theorem PairCase.at83 (a : PairCase F T r x y i j) (p : Valid F)
    (h : F.length ≤ 83 + Routes.absent F) :
    (x = stripe i ∧ Bare F i) ∨ (y = stripe j ∧ Bare F j) := by
  by_cases c : CanBuy F x 2
  · exact .inr (maxPrice p a.second a.right (fun k => by have := a.price _ _ c k;omega))
  exact .inl (maxPrice p a.first a.left c)

theorem PairCase.at84 (a : PairCase F T r x y i j) (p : Valid F)
    (h : F.length ≤ 84 + Routes.absent F) :
    x ∉ (0:Mask)::stage F ∧ y ∉ (0:Mask)::stage F ∧
    (¬CanBuy F x 1 ∨ ¬CanBuy F y 1) := by
  have u := (basicBuy p a.first a.left).1
  have v := (basicBuy p a.second a.right).1
  refine ⟨fun k => ?_,fun k => ?_,?_⟩
  · have := a.price _ _ (buyFree k) v;omega
  · have := a.price _ _ u (buyFree k);omega
  by_cases z : CanBuy F x 1
  · exact .inr fun k => by have := a.price _ _ z k;omega
  exact .inl z

end
end MC.Cut.Strip.Replay
