import FourStripes
namespace MC.Peel
open MC.Footprint
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

/-- Four pairs and four triples first become visible on stripe 5.
    Their other components carry seven independent directions. -/
theorem support015 {F : List Gate} (p : Computes F) :
    40 ≤ (F.filter (active (pair 0 ||| stripe 5))).length := by
  let C := stripe 4 ||| stripe 6
  let T := rows 5 ++ rows 6
  let U := (rows 5).take 3 ++ rows 6
  have t : inputs.all (fun x => decide (x &&& pair 0 ≠ 0 → x &&& ~~~pair 0 = 0)) := by native_decide
  have r := startReserve (C:= ~~~(pair 0)) p (first18 p (i:=0) (by decide))
    (fun _ l => of_decide_eq_true (List.all_eq_true.mp t _ l))
  have s := dropStep (D:=C) (U:=before 0) p r (by native_decide)
  have v := addStep (B:=stripe 5) (T:=T) p s (by native_decide)
  exact (dropStep (D:=0) (U:=U) p v (by native_decide)).bound

#print axioms support015
end MC.Peel
