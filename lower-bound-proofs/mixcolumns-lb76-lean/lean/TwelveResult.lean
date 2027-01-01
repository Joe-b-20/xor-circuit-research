import TwelveCase5
import TwelveCase6
import TwelveCase7
import TwelveEncode
namespace MC.Cut.Strip.Twelve
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
variable {F G : List Gate} {J : Word} {g : Gate} {x : Mask}

theorem impossible {D : List V} {t : V → T} {P : Nodes} (m : D ∈ reps) (l : P.length = 4)
    (a : P.Pairwise earlier) (w : legal (P ++ (D ++ fixed).map (ticked t))) : False := by
  obtain ⟨⟨u,e⟩,⟨v,f⟩,⟨z,g⟩,⟨y,h⟩,rfl⟩ : ∃ x y z w, P = [x,y,z,w] := by
    match P with
    | [x,y,z,w] => exact ⟨x,y,z,w,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at l
  have b : e < f := (List.pairwise_cons.mp a).1 _ List.mem_cons_self
  have c : f < g := (List.pairwise_cons.mp (List.pairwise_cons.mp a).2).1 _ List.mem_cons_self
  have d : g < h := (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp a).2).2).1 _ List.mem_cons_self
  simp only [reps,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact impossible0 u v z y e f g h (t 25) (t 51) (t 85) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible1 u v z y e f g h (t 42) (t 51) (t 85) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible2 u v z y e f g h (t 51) (t 76) (t 85) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible3 u v z y e f g h (t 51) (t 85) (t 127) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible4 u v z y e f g h (t 25) (t 51) (t 102) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible5 u v z y e f g h (t 51) (t 102) (t 127) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible6 u v z y e f g h (t 42) (t 51) (t 76) (t 62) (t 109) (t 75) (t 23) b c d w
  · exact impossible7 u v z y e f g h (t 42) (t 51) (t 127) (t 62) (t 109) (t 75) (t 23) b c d w

theorem minimum {L : List V} {D : List V} (k : Ordered L) (m : D ∈ reps)
    (s : D ++ fixed ⊆ L) : 12 ≤ L.length := by
  apply Nat.le_of_not_gt
  intro n
  obtain ⟨t,h⟩ := clock k (by omega)
  obtain ⟨P,l,r,y⟩ := pad h (by omega) m s
  exact impossible m l r y

/-- The bound counts only nonzero contributions in stripe 0. Neither
freshness nor a bound on the number of other gates is necessary. -/
theorem twelve (w : wellFormed F) (s : Sealed J F)
    (sub : J ⊆ wires F) (out : Joint.goals ⊆ J) (b : Joint.spans (Joint.diagIn J)) :
    12 ≤ Joint.area J F := by
  obtain ⟨L,k,n,h⟩ := compress w s
  obtain ⟨i,D,m,t⟩ := rotateBasis out b (fun _ a => h _ (sub a) a)
  have v := minimum (rotateOrdered k i) m t
  rw [List.length_map] at v
  exact Nat.le_trans v n
#print axioms MC.Cut.Strip.Twelve.twelve
end MC.Cut.Strip.Twelve
