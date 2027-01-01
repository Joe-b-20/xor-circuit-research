import SupplyEight
import SupplyWide
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6600000
set_option maxRecDepth 16000
variable {G : List Gate} {I S : Word} {A : Terms}

theorem noFour (w : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (hi : small I 7) (lo : small I 2) (n : G.length ≤ 13)
    (z0 : (0:Mask) ∈ I) (h : hit A) (s : ∀ t ∈ A, t.2 ∈ G.map val ++ I) :
    5 ≤ A.length := by
  apply Nat.le_of_not_gt;intro e
  obtain ⟨a,b,c,d,u,v,x,z,l,q,_⟩ := padded A h (by omega)
  let J := I.filter clearAt
  have sub : J ⊆ I := fun _ m => (List.mem_filter.mp m).1
  have basicJ : basic J := ⟨fun _ m => p.1 _ (sub m),fun i j _ m => p.2 i j _ (sub m)⟩
  have run : containsAll J G := pure13 w o p n
  have ev := runEven run (fun _ m => (List.mem_filter.mp m).2)
  have stay (u : Mask) (v : u ∈ G.map val ++ I) (k : clearAt u) : u ∈ G.map val ++ J :=
    List.mem_append.mpr ((List.mem_append.mp v).imp_right fun m => List.mem_filter.mpr ⟨m,k⟩)
  have oh : primary (col 3) ⊆ G.map val ++ J :=
    fun _ m => stay _ (o m) (List.all_eq_true.mp needed.1 _ m)
  have sx : ∀ t ∈ [(a,u),(b,v),(c,x),(d,z)], t.2 ∈ G.map val ++ I := by
    intro t m
    rcases List.mem_cons.mp (q m) with rfl|b
    · exact List.mem_append.mpr (.inr z0)
    exact s _ b
  simp only [List.forall_mem_cons] at sx
  have ok (u : Mask) (m : u ∈ G.map val ++ I) : allowed u := by
    rcases List.mem_append.mp m with k|k
    · exact .inl (ev u (List.mem_append.mpr (.inl k)))
    exact allowedSource p k
  obtain ⟨i,j,k,g⟩ := useful l (ok _ sx.1) (ok _ sx.2.1) (ok _ sx.2.2.1) (ok _ sx.2.2.2.1)
  have src (u : Mask) (m : u ∈ G.map val ++ I) (a : Nib) (y : clearAt (off a u)) :
      off a u ∈ G.map val ++ J :=
    stay _ (by unfold off;split;exact List.mem_append.mpr (.inr z0);exact m) y
  have dest : primary (eight a b c d u v x z) ⊆ G.map val ++ J := by
    change primary (col 3) ++ [off a u,off b v,off c x,off d z] ⊆ _
    exact List.append_subset.mpr ⟨oh, List.cons_subset.mpr ⟨src _ sx.1 _ i,
      List.cons_subset.mpr ⟨src _ sx.2.1 _ j,List.cons_subset.mpr ⟨src _ sx.2.2.1 _ k,
      List.cons_subset.mpr ⟨src _ sx.2.2.2.1 _ g,List.nil_subset _⟩⟩⟩⟩⟩
  have init : (side (eight a b c d u v x z)).map down ⊆ wide := by
    have t : ∀ a : Nib, down (lab a) ∈ wide := by native_decide
    change [1,2,4,8,down (lab a),down (lab b),down (lab c),down (lab d)] ⊆ wide
    simp only [List.cons_subset,List.nil_subset,and_true]
    exact ⟨by decide,by decide,by decide,by decide,t _,t _,t _,t _⟩
  obtain ⟨B,E,f,nd,len⟩ := factor run dest
  have sh (i : Nat) (a : small I i) : small J i := limited a (fun _ m => booked _ (sub m))
  have cost := roomWide f nd (matchEight l) init basicJ.2
    (cap (sh 7 hi) (fun _ m => (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1)
      (by decide) f.src nd basicJ)
    (cap (sh 2 lo) (fun _ m => (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).2)
      (by decide) f.src nd basicJ)
  rw [show (eight a b c d u v x z).length = 8 by rfl] at len
  omega
#print axioms noFour
end MC.Cut.Strip.Supply
