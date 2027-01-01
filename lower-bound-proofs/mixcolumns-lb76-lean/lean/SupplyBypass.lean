import SupplyUsed
import SupplyTwist
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000
variable {G : List Gate} {I J : Word} {x u v w z : Mask} {a b c d : Nib}

theorem noDiag (wf : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (n : G.length = 13)
    (i : v ∈ G.map val ++ I) (j : w ∈ G.map val ++ I) (k : z ∈ G.map val ++ I)
    (b : Right.base3 (point v) (point w) (point z)) : False := by
  obtain ⟨L,K,d,m,_,q⟩ := units wf p
  have goals : Right.got L := by
    intro t w
    rw [←needed.2.2.1] at w
    obtain ⟨e,u,rfl⟩ := List.mem_map.mp w
    exact (q _ (o u)).1
  have low := Right.directCount d goals (q _ i).1 (q _ j).1 (q _ k).1 b
  have hi := rankOf (K:=K) needed.2.2.2 (by
    intro a m
    have u := List.mem_of_mem_take m
    exact (q _ (o u)).2 (bne_iff_ne.mp (List.all_eq_true.mp needed.2.1 _ u)))
  change 3 ≤ K.length at hi
  omega

theorem forceOthers (l : lines a b c d u v w z) (e : nib 3 u = 0) :
    nib 3 v ≠ 0 ∧ nib 3 w ≠ 0 ∧ nib 3 z ≠ 0 ∧
      (nib 7 u = 0 → Right.base3 (point v) (point w) (point z)) := by
  simp only [lines,xor4,nib,Right.base3,Twelve.diag,point,Twelve.pack,Joint.image,stripe,V] at *
  bv_decide (config := {timeout := 150})

theorem altered (l : lines a b c d u v w z) (e : nib 3 u = 0) (q : nib 2 u = 0) :
    shifted (down (lab a)) (seven v w z (down (lab b)) (down (lab c)) (down (lab d))) := by
  have eq : (row 3,row 11,row 19,row 27) =
    (0x08088c84#32,0x088c8408#32,0x8c840808#32,0x8408088c#32) := by decide
  obtain ⟨r,s,t,m⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj |>.imp_right (And.imp_right Prod.mk.inj)
  simp only [shifted,seven,pull,List.foldr_cons,List.foldr_nil,r,s,t,m,down,lines,xor4,nib,lab,V] at *
  bv_decide (config := {timeout := 150})

theorem foreignSignal (wf : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (n : G.length = 13) (hi : small I 7) (lo : small I 2)
    (e : nib 3 u = 0) (s : nib 2 u = 0 ∨ nib 7 u = 0) (l : lines a b c d u v w z)
    (i : v ∈ G.map val ++ I) (j : w ∈ G.map val ++ I) (k : z ∈ G.map val ++ I) : False := by
  obtain ⟨hv,hw,hz,q⟩ := forceOthers l e
  rcases s with s|s
  case inr => exact noDiag wf o p n i j k (q s)
  let J := I.filter clearAt
  have run : containsAll J G := pure13 wf o p (by omega)
  have sub : J ⊆ I := fun _ m => (List.mem_filter.mp m).1
  have basicJ : basic J := ⟨fun _ m => p.1 _ (sub m),fun i j _ m => p.2 i j _ (sub m)⟩
  have stay (x : Mask) (a : x ∈ G.map val ++ I) (u : nib 3 x ≠ 0) : x ∈ G.map val ++ J :=
    List.mem_append.mpr ((List.mem_append.mp a).imp_right fun m =>
      List.mem_filter.mpr ⟨m,(allowedSource p m).resolve_right u⟩)
  let T := seven v w z (down (lab b)) (down (lab c)) (down (lab d))
  have dest : primary T ⊆ G.map val ++ J := by
    change primary (col 3) ++ [v,w,z] ⊆ _
    have oh : primary (col 3) ⊆ G.map val ++ J :=
      fun _ m => List.mem_append.mpr ((List.mem_append.mp (o m)).imp_right
        fun h => List.mem_filter.mpr ⟨h,List.all_eq_true.mp needed.1 _ m⟩)
    exact List.append_subset.mpr ⟨oh, List.cons_subset.mpr ⟨stay _ i hv,
      List.cons_subset.mpr ⟨stay _ j hw,List.cons_subset.mpr ⟨stay _ k hz,List.nil_subset _⟩⟩⟩⟩
  have init : (side T).map down ⊆ wide := by
    have y : ∀ a : Nib, down ((down (lab a)).zeroExtend 32) ∈ wide := by native_decide
    simp only [T,seven,side,List.map_cons,List.map_nil,List.cons_subset,List.nil_subset,and_true]
    exact ⟨by decide,by decide,by decide,by decide,y _,y _,y _⟩
  obtain ⟨B,E,f,nd,len⟩ := factor run dest
  have sh (i : Nat) (a : small I i) : small J i := limited a (fun _ m => booked _ (sub m))
  have cost := roomTen f nd (altered l e s) init (fun _ m => basicJ.1 _ (f.src m)) basicJ.2
    (cap (sh 7 hi) (fun _ m => (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1)
      (by decide) f.src nd basicJ)
    (cap (sh 2 lo) (fun _ m => (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2)
      (by decide) f.src nd basicJ)
  rw [show T.length = 7 by rfl] at len;omega
#print axioms foreignSignal
end MC.Cut.Strip.Supply
