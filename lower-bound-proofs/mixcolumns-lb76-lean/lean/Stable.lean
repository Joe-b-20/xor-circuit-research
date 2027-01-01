import Double
import SlotLimit
import PlaneBound
namespace MC.Reverse
open MC.Sharing MC.Short
set_option maxHeartbeats 4000000

variable {t : Bool} {F T gs : List Gate} {u : Int}

theorem tracedStep (ok : Run t gs) (m : Least gs.length) (p : Bill gs (billKey t) u) :
    ∃ ds v, Run (!t) ds ∧ Bill ds (billKey (!t)) v ∧ ds.length = gs.length ∧
      History (start t) (stop t) gs ds ∧
      128 + score t gs + 3*X gs - 3*(gs.length : Int) ≤ 2*Y ds - 2*Y gs ∧
      3*(128 + score t gs + 3*X gs - 3*(gs.length : Int) + 2*Y gs) ≤ v - 12*X ds - 4*Y ds ∧
      ∀ f, 6*(96 + score t gs + pressure t f gs - (gs.length : Int) - X gs) ≤
        (v - 4*Y ds) - (u - 4*Y gs) := by
  have fr := freshLeast ok m
  obtain ⟨ds,r,v,a,trace,key,b,l,o⟩ := transposeTraced ok fr
  have c := Nat.le_antisymm l (m _ _ a)
  obtain ⟨_,_,h,tax,j⟩ := o c
  have i := hits ok
  have ll := load_eq t gs
  have A : invoice t gs = 26*((gs.filter (hit t)).length : Int) + 8*score t gs := by
    rw [account]
    unfold score extra N HH;omega
  rw [p.unique key ok.1 fr]
  refine ⟨ds,v,a,b,c,trace c,by omega,by omega,?_⟩
  intro f
  have := j f
  omega

theorem maximize {D : Type} (p : D → Prop) (f : D → Int)
    (w : ∃ x, p x) (n : Nat) (rangeP : ∀ x, p x → 0 ≤ f x ∧ f x ≤ (n : Int)) :
    ∃ x, p x ∧ ∀ y, p y → f y ≤ f x := by
  apply Classical.byContradiction
  intro fail
  have grow (j : Nat) : ∃ x, p x ∧ (j : Int) ≤ f x := by
    induction j with
    | zero =>
      obtain ⟨x,h⟩ := w
      exact ⟨x,h,(rangeP _ h).1⟩
    | succ k ih =>
      obtain ⟨x,h,a⟩ := ih
      apply Classical.byContradiction
      intro no
      refine fail ⟨x,h,?_⟩
      intro y u
      have q : ¬ (k.succ : Int) ≤ f y := fun z => no ⟨y,u,z⟩
      omega
  obtain ⟨x,h,b⟩ := grow (n+1)
  have := rangeP x h
  omega

/-- Maximize the even-even count and, among ties, the bill, in the
forward orientation only. -/
theorem maxForward (hc : Computes gs) :
    ∃ F v, Run false F ∧ Least F.length ∧ F.length ≤ gs.length ∧ Bill F (billKey false) v ∧
      ∀ R w, Run false R → R.length = F.length → Bill R (billKey false) w →
        Y R ≤ Y F ∧ (Y R = Y F → w ≤ v) := by
  obtain ⟨C,_,ok,_,l,_,e,_⟩ := paired (asRun hc)
  obtain ⟨_,v,_,_,p,_⟩ := transpose ok (freshLeast ok l)
  let adm := fun z : List Gate × Int => Run false z.1 ∧ z.1.length = C.length ∧ Bill z.1 (billKey false) z.2
  obtain ⟨z,w,k⟩ := maximize adm (fun z => Y z.1) ⟨(C,v),ok,rfl,p⟩ C.length
    (fun u h => h.2.1 ▸ Y_range u.1)
  obtain ⟨⟨F,u⟩,⟨⟨a,b,j⟩,i⟩,r⟩ :=
    maximize (fun y => adm y ∧ Y y.1 = Y z.1) Prod.snd ⟨z,w,rfl⟩ (12*C.length) (by
      intro y hy
      have := hy.1.2.2.range
      rw [hy.1.2.1] at this
      omega)
  change F.length = C.length at b
  change Y F = Y z.1 at i
  refine ⟨F,u,a,b.symm ▸ l,by omega,j,?_⟩
  intro R w o g t
  have legal : adm (R,w) := ⟨o,g.trans b,t⟩
  exact ⟨i.symm ▸ (show Y R ≤ Y z.1 from k _ legal),fun s => r _ ⟨legal,s.trans i⟩⟩

def helpers (t : Bool) (gs : List Gate) :=
  (oddResults gs).filter (fun x => !(core t).contains x)

theorem helpCount (ok : Run t gs) (fr : Fresh gs) :
    (gs.length : Int) = 32 + (helpers t gs).length + X gs + Y gs := by
  have l : (oddResults gs).length = (helpers t gs).length + (gs.filter (hit t)).length := by
    clear ok fr
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      have v : hit t g = true ↔ val g ∈ core t := by simp [hit,kindB]
      by_cases m : val g ∈ core t
      · have o := boundary_odd t _ m
        simp [oddResults,helpers,m,v.mpr m,o] at *
        omega
      have u : hit t g = false := Bool.eq_false_iff.mpr (mt v.mp m)
      cases oo : oddMask (val g) <;> simp [oddResults,helpers,m,u,oo] at * <;> omega
  have := oddCount gs
  rw [exact_hits ok fr] at l
  omega

/-- One pair witnesses every listed constraint. -/
structure Stable (F T : List Gate) (e r : Int) : Prop where
  forward : Run false F
  dual : Run true T
  minimum : Least F.length
  sameLength : T.length = F.length
  frontUse : NoLeaf false F
  backUse : NoLeaf true T
  history : History (start false) (stop false) F T
  fOdd : 0 ≤ e ∧ e ≤ Y F
  tOdd : 0 ≤ r ∧ r ≤ Y T
  fCap : 128 + score false F + 3*X F - 3*(F.length : Int) ≤ 2*Y T - 2*Y F
  tCap : 128 + score true T + 3*X T - 3*(F.length : Int) ≤ 2*Y F - 2*Y T
  fTagged : 128 + score false F + 3*X F - 3*(F.length : Int) + 2*Y F ≤ 2*r
  tTagged : 128 + score true T + 3*X T - 3*(F.length : Int) + 2*Y T ≤ 2*e
  fPay : ∀ f, 96 + score false F + pressure false f F - (F.length : Int) + X F - 2*X T ≤ r - e
  tPay : ∀ g, 96 + score true T + pressure true g T - (F.length : Int) + X T - 2*X F ≤ e - r

theorem simultaneous (hc : Computes gs) :
    ∃ F T e r, Stable F T e r ∧ F.length ≤ gs.length := by
  obtain ⟨F,u,o,m,l,p,maxi⟩ := maxForward hc
  obtain ⟨T,v,w,d,t,s,fy,ft,fp⟩ := tracedStep o m p
  have mt : Least T.length := t.symm ▸ m
  obtain ⟨R,k,a,b,j,z,ty,tt,tp⟩ := tracedStep w mt d
  have len := j.trans t
  have mr : Least R.length := len.symm ▸ m
  obtain ⟨x,_,y,h⟩ := double o w a (freshLeast w mt) (freshLeast a mr) s z len
  obtain ⟨q,hi⟩ := maxi R k a len b
  have fixed := Int.le_antisymm y q
  have leaf := (h fixed).2
  have bill := hi fixed.symm
  obtain ⟨e,i,g,uEq⟩ := billEE p
  obtain ⟨r,n,c,vEq⟩ := billEE d
  change 128 + score true T + 3*X T - 3*(T.length : Int) ≤ _ at ty
  change 3*(128 + score true T + 3*X T - 3*(T.length : Int) + 2*Y T) ≤ _ at tt
  refine ⟨F,T,e,r,⟨o,w,m,t,leaf,noLeaf s,s,⟨i,g⟩,⟨n,c⟩,fy,by omega,by omega,by omega,?_,?_⟩,l⟩
  · intro f;have := fp f;omega
  intro g
  have : 6*(96 + score true T + pressure true g T - (T.length : Int) - X T) ≤
      (k - 4*Y R) - (v - 4*Y T) := tp g
  omega

#print axioms MC.Reverse.simultaneous
end MC.Reverse
