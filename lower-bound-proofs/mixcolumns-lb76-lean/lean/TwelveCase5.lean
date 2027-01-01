import TwelveCase2
namespace MC.Cut.Strip.Twelve
set_option maxHeartbeats 180000000
set_option maxRecDepth 50000
theorem impossible5 (a b c d : V) (e f g h l m n p q r s : T)
    (ha : e < f) (hb : f < g) (hc : g < h)
    (ok : legal [(a,e),(b,f),(c,g),(d,h),(51,l),(102,m),(127,n),(62,p),(109,q),(75,r),(23,s)]) :
    False := by
  simp only [V,T,legal,cheap,free,List.all_cons,List.all_nil,List.any_cons,List.any_nil] at *
  bv_decide (config := {timeout:=450})
#print axioms impossible5
end MC.Cut.Strip.Twelve
