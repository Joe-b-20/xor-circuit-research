import RightSlice
namespace MC.Cut.Strip.Right
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
open Joint
variable {S I J : Word}

theorem takes11 (wf : wellFormed F) (closed : Sealed S F) (sub : S ⊆ wires F)
    (out : goals ⊆ S) (pure : ∀ x ∈ I, Pure x) (per : Permits I J 1)
    (allow : ∀ x ∈ J, nib 1 x = 0 → x = 0 ∨ x ∈ S)
    (near : book 1 I ∈ Back.nearSet) (run : containsAll J G)
    (dest : primary (col 1) ⊆ G.map val ++ J)
    (budget : Strip.L Kind.first (book 1 I) + G.length ≤ 11) : 11 ≤ area S F := by
  obtain ⟨L,k,n,h⟩ := compress wf closed
  have o : got L := by
    intro v m
    rw [show Twelve.fixed = goals.map Twelve.pack by native_decide] at m
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp m
    exact h _ (sub (out y)) (out y)
  refine Nat.le_trans (forceEleven (j:=1) (I:=I) (G:=G) (.inl rfl) k o linearPack
    (by decide) (by unfold targets;native_decide) ?_ ?_ near run dest budget) n
  · intro x m b
    rcases per x m with u|u
    · have l := pure x u 1 (by decide) b
      refine ⟨l,u,?_⟩
      unfold localTo stripe at l
      unfold Twelve.pack V;bv_decide
    rw [(freeAt (j:=1) (.inl rfl)).2.1] at u
    exact (b (vanish (by decide) u)).elim
  intro x m b
  rcases allow x m b with rfl|v
  · exact .inl (by decide)
  exact h x (sub v) v
end MC.Cut.Strip.Right
