import PathFive
import GateUnique
import GoodLabels
import SixSigns
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open TwoHoles
open Joint Lens Flow
private def endpoint (F : List Gate) (g : Gate) := g.1 ∈ wires F ∧ g.2 ∈ wires F ∧
        quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2

theorem fromExit (p : Valid F) (m : g ∈ exits2 F) : endpoint F g := by
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  have w : val g ∈ primary (col 2) := List.contains_iff_mem.mp a
  have q : quiet (val g) := List.all_eq_true.mp
    (show (primary (col 2)).all quiet by native_decide) _ w
  have h := (keyZero _).mp q
  rw [val,keyAdd] at h
  have z : quiet g.1 ≠ true := by simpa using b
  obtain ⟨l,r⟩ := Flow.parents p u
  exact ⟨l,r,z,fun t => z ((quietSame2 w).trans t),by bv_decide⟩

theorem pathsAt15 (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) (n : (roots F).Nodup) :
    ∃ L U, (∀ a ∈ L, a.2 ∈ wires F ∧ quiet a.2 ∧ a.2 ∉ primary (col 2)) ∧
      (Innovations.sums (L.map Prod.snd)).Nodup ∧
      subsum L 1 = row 2 ∧ subsum L 2 = row 10 ∧ subsum L 4 = row 18 ∧
      subsum L 8 = row 26 ∧ U.length ≤ 5 ∧ known L U := by
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  obtain ⟨b,mb,eb⟩ := List.mem_map.mp (out (show row 10 ∈ primary (col 2) by decide))
  obtain ⟨c,mc,ec⟩ := List.mem_map.mp (out (show row 18 ∈ primary (col 2) by decide))
  obtain ⟨d,md,ed⟩ := List.mem_map.mp (out (show row 26 ∈ primary (col 2) by decide))
  have pair : ∀ g ∈ [a,b,c,d], endpoint F g := by
    intro g e
    apply fromExit p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨L,U,eq,aa,bb,cc,dd,len,ad⟩ := fiveSigns (a:=a) (b:=b) (c:=c) (d:=d) p.ok.1 n pair
  obtain ⟨nd,mem⟩ := safeLabels p out num
  rw [←eq] at mem nd
  exact ⟨L,U,(fun _ w => mem _ (List.mem_map_of_mem w)),nd,aa.trans ea,bb.trans eb,
    cc.trans ec,dd.trans ed,len,ad⟩

theorem pathConflict (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96) : False := by
  obtain ⟨_,_,_,h,t,_,_,_,out,num,u,_⟩ := tight96 p l s r
  have n := Exterior.unique p (by omega) (by omega) (by omega)
  obtain ⟨L,U,w,nd,a,b,c,d,len,ad⟩ := pathsAt15 p out num n
  exact sixSignatures (L:=L) p l s r w nd a b c d len ad

/-- This particular shape at physical size 76 requires routed cost at least 97. -/
theorem route97 (ok : Computes F) (l : F.length ≤ 76) (s : affected F = [0,2,3]) :
    97 ≤ routedCost F ∧ 21 + absent F ≤ repeats F := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have h : 96 < routedCost F := Nat.lt_of_not_le (pathConflict p l s)
  have := Routes.balance F
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
