import ChargeCost
import FanWalk
import Core97
import SlotLimit
import PlaneBound
namespace MC.Reverse
open MC.Sharing MC.Short
set_option maxHeartbeats 4000000

variable {t : Bool} {F T gs : List Gate} {u : Int}

theorem tracedFan (ok : Run t gs) (m : Least gs.length) (p : Bill gs (billKey t) u) :
    ∃ ds v, Run (!t) ds ∧ Bill ds (billKey (!t)) v ∧ ds.length = gs.length ∧
      History (start t) (stop t) gs ds ∧ fan gs (start t) ≤ Y ds ∧
      128 + score t gs + 3*X gs - 3*(gs.length : Int) ≤ 2*Y ds - 2*Y gs ∧
      3*(128 + score t gs + 3*X gs - 3*(gs.length : Int) + 2*Y gs) ≤ v - 12*X ds - 4*Y ds ∧
      ∀ f, 6*(96 + score t gs + pressure t f gs - (gs.length : Int) - X gs) ≤
        (v - 4*Y ds) - (u - 4*Y gs) := by
  have fr := freshLeast ok m
  obtain ⟨ds,r,v,a,trace,key,b,l,fanh,o⟩ := transposeFan ok fr
  have c := Nat.le_antisymm l (m _ _ a)
  obtain ⟨_,_,h,tax,j⟩ := o c
  have i := hits ok
  have ll := load_eq t gs
  have A : invoice t gs = 26*((gs.filter (hit t)).length : Int) + 8*score t gs := by
    rw [account]
    unfold score extra N HH;omega
  rw [p.unique key ok.1 fr]
  refine ⟨ds,v,a,b,c,trace c,fanh c,by omega,by omega,?_⟩
  intro f
  have := j f
  omega

theorem simultaneousFan (hc : Computes gs) :
    ∃ F T e r, Stable F T e r ∧ F.length ≤ gs.length ∧ fan F (start false) ≤ Y T ∧ fan T (start true) ≤ Y F := by
  obtain ⟨F,u,o,m,l,p,maxi⟩ := maxForward hc
  obtain ⟨T,v,w,d,t,s,fanF,fy,ft,fp⟩ := tracedFan o m p
  have mt : Least T.length := t.symm ▸ m
  obtain ⟨R,k,a,b,j,z,fanT,ty,tt,tp⟩ := tracedFan w mt d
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
  refine ⟨F,T,e,r,⟨o,w,m,t,leaf,noLeaf s,s,⟨i,g⟩,⟨n,c⟩,fy,by omega,by omega,by omega,?_,?_⟩,l,fanF,Int.le_trans fanT q⟩
  · intro f;have := fp f;omega
  intro g
  have : 6*(96 + score true T + pressure true g T - (T.length : Int) - X T) ≤
      (k - 4*Y R) - (v - 4*Y T) := tp g
  omega

end MC.Reverse
