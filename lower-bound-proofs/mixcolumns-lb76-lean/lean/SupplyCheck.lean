import SupplyModel
namespace MC.Cut.Strip.Supply
open Twelve
set_option maxHeartbeats 220000000
set_option maxRecDepth 60000
theorem impossible (a b c h i j p q r x y : V) (u v w d e f k l m n s t : T)
    (high : ok3 top a b c) (mixed : ok3 Twelve.diag h i j) (low : ok3 lower p q r)
    (xy : x ≤ y)
    (o : together a b c [(30,u),(61,v),(107,w),(71,d),(h,e),(i,f),(j,k),
         (p,l),(q,m),(r,n),(x,s),(y,t)]) : False := by
  simp only [ok3,top,lower,Twelve.diag,together,raw,T,V,List.all_cons,List.any_cons,
    List.all_nil,List.any_nil,List.contains_cons,List.contains_nil] at *
  bv_decide (config := {timeout := 600})
#print axioms impossible
end MC.Cut.Strip.Supply
