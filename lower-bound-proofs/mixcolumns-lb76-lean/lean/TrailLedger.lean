import TrailPath
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

abbrev Rate := Nat → Nat

def amountIn (r : Nat) (f : Rate) := (positions.map fun i => if block i = r then f i else 0).sum
def CanSave (F : List Gate) (r n : Nat) :=
  ∃ P : Bundle.Plan, P.root = F ∧ Bundle.Valid P ∧
    n + amountIn r (Bundle.size P) ≤ amountIn r (Routes.size F)

def onBlock (r : Nat) (f : Nat → Gate → Bool) (j : Nat) (g : Gate) :=
  if block j = r then f j g else true
def rates (F : List Gate) (f : Nat → Gate → Bool) (i : Nat) :=
  (F.filter fun g => privateAt F i g && f i g).length

theorem regionBill (F : List Gate) (r : Nat) (f : Nat → Gate → Bool) :
    Lens.saving F (onBlock r f) + amountIn r (rates F f) = amountIn r (Routes.size F) := by
  have h : (positions.map (rates F (onBlock r f))).sum + amountIn r (Routes.size F) =
      (positions.map (Routes.size F)).sum + amountIn r (rates F f) := by
    unfold amountIn
    generalize positions = L
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
          List.sum_cons,List.sum_cons]
      by_cases y : block i = r
      · have a : rates F (onBlock r f) i = rates F f i := by simp [rates,onBlock,y]
        rw [if_pos y,if_pos y,a];omega
      have a : rates F (onBlock r f) i = Routes.size F i := by simp [rates,onBlock,y,Routes.size]
      rw [if_neg y,if_neg y,a];omega
  have z : kept F + (positions.map (Routes.size F)).sum =
      kept F + (positions.map (rates F (onBlock r f))).sum + Lens.saving F (onBlock r f) :=
    Lens.bill F (onBlock r f)
  omega

theorem oldCredit (p : Valid F) {n : Nat} (w : Earns F r n) : CanSave F r n := by
  obtain ⟨f,h,m⟩ := w
  let family := fun j => if j = r then f else seeAt
  have a : ∀ j, Legal F (atBlock j) (family j) := by
    intro j;unfold family;split
    next e => subst j;exact h
    exact Flow.ordinary p _
  let z := splice family
  have b : Legal F whole z := paste a
  have e : onBlock r (Flow.active F z) = Flow.fee F (atBlock r) f := by
    funext i g
    by_cases v : block i = r
    · simp [onBlock,Flow.fee,atBlock,z,Flow.active,tax,passSplice,splice,family,v]
    simp [onBlock,Flow.fee,atBlock,v]
  refine ⟨_,rfl,Flow.baseOK p p.ok.1 p.fr b,?_⟩
  have s : Bundle.size (Flow.build F F z) = rates F (Flow.active F z) := by
    funext i;simp [Bundle.size,Flow.build,runInk,rates,Flow.active]
  rw [s,←regionBill F r (Flow.active F z),e]
  exact Nat.add_le_add_right m _

def bind (F : List Gate) (P : Nat → Bundle.Plan) : Bundle.Plan :=
  ⟨F,fun i => (P (block i)).run i⟩

theorem bindOK (p : Valid F) {P : Nat → Bundle.Plan}
    (q : ∀ r, (P r).root = F ∧ Bundle.Valid (P r)) : Bundle.Valid (bind F P) := by
  have b (i) : Bundle.supply (bind F P) i = Bundle.supply (P (block i)) i := by
    by_cases d : dropHigh i
    · simp only [Bundle.supply,Bundle.carry,Bundle.direct,bind,blockEq d,(q _).1]
    rw [Bundle.plain _ d,Bundle.plain _ d,(q _).1];rfl
  refine ⟨p.ok.1,p.fr,?_,?_⟩
  · intro i s;rw [b];exact (q _).2.ready _ s
  intro i s;rw [Bundle.stock,b];exact (q _).2.out _ s

theorem account (f : Rate) :
    (blocks.map fun r => amountIn r f).sum = (positions.map f).sum := by
  have e : positions = [0,1,2,3,4,5,6,7] := by decide
  simp [amountIn,e,blocks,block,dropHigh]
  <;> omega

theorem aggregate (p : Valid F) (d : Rate) (h : ∀ r, CanSave F r (d r)) :
    88 + (blocks.map d).sum ≤ routedCost F := by
  let P := fun r => Classical.choose (h r)
  have q (r) : (P r).root = F ∧ Bundle.Valid (P r) ∧
      d r + amountIn r (Bundle.size (P r)) ≤ amountIn r (Routes.size F) :=
    Classical.choose_spec (h r)
  let f := Bundle.size (bind F P)
  have u (r) : amountIn r f = amountIn r (Bundle.size (P r)) := by
    unfold amountIn
    congr 1;apply List.map_congr_left
    intro i _
    by_cases z : block i = r
    · simp [z,f,Bundle.size,bind]
    rw [if_neg z,if_neg z]
  have b (L : List Nat) :
      (L.map d).sum + (L.map fun r => amountIn r f).sum ≤
      (L.map fun r => amountIn r (Routes.size F)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,u]
      have := (q i).2.2;omega
  have t := b blocks
  rw [account,account] at t
  have y : 88 ≤ kept F + (positions.map f).sum :=
    Bundle.cost88 (bindOK p (P:=P) (fun r => ⟨(q r).1,(q r).2.1⟩))
  unfold routedCost;omega

end
end MC.Cut.Strip.Trail
