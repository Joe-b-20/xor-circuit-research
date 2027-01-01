import SupplySource
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G : List Gate} {I : Word} {x y z : Mask}

def ready (I : Word) (G : List Gate) :=
  primary (col 3) ⊆ G.map val ++ I ∧
  ∃ x ∈ G.map val ++ I, ∃ y ∈ G.map val ++ I, ∃ z ∈ G.map val ++ I, basis x y z

theorem sixteen (w : containsAll I G) (r : ready I G) (p : basic I)
    (hi : small I 7) (lo : small I 2) (a1 : cleanSource I 7) (a2 : cleanSource I 2) :
    16 ≤ G.length := by
  obtain ⟨s,x,h,y,i,z,j,k⟩ := r
  obtain ⟨a,_,m⟩ := List.any_eq_true.mp (tags _ _ _ k.1)
  obtain ⟨b,_,m⟩ := List.any_eq_true.mp m
  obtain ⟨c,_,m⟩ := List.any_eq_true.mp m
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp m
  have y0 : primary (seven x y z a b c) ⊆ G.map val ++ I := by
    change (primary (col 3) ++ [x,y,z]) ⊆ _
    exact List.append_subset.mpr ⟨s,by simp [h,i,j]⟩
  have d : (side (seven x y z a b c)).map down = raw a b c := by
    simp only [seven,side,List.map_cons,List.map_nil,raw,down]
    have t (x : V) : (x.zeroExtend 32).truncate 7 = x := by bv_decide
    rw [t a,t b,t c];rfl
  have z0 := recover k v
  simp only [Bool.or_eq_true] at u
  rcases u with ((((u|u)|u)|u)|u)|u <;>
    exact coreBound w y0 z0 (by rw [d];simp [raw]) u rfl p hi lo a1 a2
end MC.Cut.Strip.Supply
