import ProjectionPairRank
namespace MC.Peel
open MC.Innovations

def independent : List Mask → Bool
  | [] => true
  | x::xs => !(sums xs).contains x && independent xs

theorem nodup {L : List Mask} (h : independent L) : (sums L).Nodup := by
  induction L with
  | nil => simp [sums]
  | cons a L ih =>
    obtain ⟨t,v⟩ := Bool.and_eq_true_iff.mp h
    have n : a ∉ sums L := by simpa using t
    have u := ih v
    apply List.nodup_append.mpr
    refine ⟨u,List.pairwise_map.mpr (List.Pairwise.imp (fun d e => d ((BitVec.xor_right_inj a).mp e)) u),?_⟩
    intro x mx y my eq
    obtain ⟨z,m,rfl⟩ := List.mem_map.mp my
    have d := add mx m
    rw [eq,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at d
    exact n d
end MC.Peel
