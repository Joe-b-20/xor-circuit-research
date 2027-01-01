import SupplyWide
namespace MC.Cut.Strip.Supply
open Twelve
set_option maxHeartbeats 200000000
set_option maxRecDepth 50000

def twist (t a : V) := Twelve.diag a || Twelve.diag (a ^^^ t)
def twisted (t a b c : V) := (t &&& 15) == 0 && twist t a && twist t b && twist t c &&
  (a &&& 15) < (b &&& 15) && (b &&& 15) < (c &&& 15) && ((a ^^^ b ^^^ c) &&& 15) != 0

theorem noTen (a b c t p q r x y z : V) (i j k l m n o d e f : T)
    (low : ok3 lower p q r) (h : twisted t a b c) (xy : x ≤ y) (yz : y ≤ z)
    (s : [a,b,c] ⊆ [30,61,107,71,p,q,r,x,y,z])
    (u : works wide [(30,i),(61,j),(107,k),(71,l),(p,m),(q,n),(r,o),(x,d),(y,e),(z,f)]) : False := by
  simp only [List.cons_subset,List.nil_subset,and_true,List.mem_cons,List.not_mem_nil,or_false] at s
  simp only [ok3,lower,twisted,twist,Twelve.diag,works,wide,T,V,List.all_cons,List.any_cons,
    List.all_nil,List.any_nil,List.contains_cons,List.contains_nil] at *
  bv_decide (config := {timeout := 500})
#print axioms noTen
end MC.Cut.Strip.Supply
