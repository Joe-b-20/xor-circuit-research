import SupplyRead
import SupplyCheck
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 7000000
set_option maxRecDepth 14000
variable {A B : Board} {I : Word} {G E : List Gate} {j : Nat} {a b c : V}
def pattern (A : Board) : Prop :=
  down (pull A 3) = 30 ∧ down (pull A 11) = 61 ∧ down (pull A 19) = 107 ∧
  down (pull A 27) = 71 ∧ down (pull A 2) = 9 ∧ down (pull A 10) = 3 ∧
  down (pull A 18) = 6 ∧ down (pull A 7) = 25 ∧ down (pull A 15) = 51 ∧
  down (pull A 23) = 102

theorem separateAll (a b c h i j p q r : V)
    (topT : ok3 top a b c) (d : ok3 Twelve.diag h i j) (s : ok3 lower p q r) :
    let R := [30,61,107,71,h,i,j,p,q,r]
    R.Nodup ∧ ∀ x ∈ R, x ∉ raw a b c := by
  simp only [List.forall_mem_cons]
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,
    List.not_mem_nil,raw,ok3,lower,Twelve.diag,top,V] at *
  bv_decide

theorem room (f : Factor I (side A) A B E) (nd : (primary B).Nodup)
    (z : pattern A) (init : (side A).map down ⊆ raw a b c) (w : ok3 top a b c)
    (single : ∀ i ∈ [3,11,19,27], ∀ x ∈ I, x.getLsbD i → x = unit i)
    (hi : (labelsAt B 7).length ≤ 3) (lo : (labelsAt B 2).length ≤ 3) :
    23 ≤ E.length + B.length := by
  unfold pattern at z
  simp only [f.mat] at z
  obtain ⟨u,v,x,y,d,e,g,l,m,n⟩ := z
  have part (j : Nat) (i : Nat) (b : i ∈ List.range 4) : down (pull B (j+8*i)) ∈ subspace (labelsAt B j) := atBit b
  have l1 : 9 ∈ subspace (labelsAt B 2) := d ▸ part 2 0 (by decide)
  have l2 : 3 ∈ subspace (labelsAt B 2) := e ▸ part 2 1 (by decide)
  have l3 : 6 ∈ subspace (labelsAt B 2) := g ▸ part 2 2 (by decide)
  have h1 : 25 ∈ subspace (labelsAt B 7) := l ▸ part 7 0 (by decide)
  have h2 : 51 ∈ subspace (labelsAt B 7) := m ▸ part 7 1 (by decide)
  have h3 : 102 ∈ subspace (labelsAt B 7) := n ▸ part 7 2 (by decide)
  obtain ⟨p,q,r,t,s⟩ := subsetSpan lo (.inl ⟨l1,l2,l3⟩)
  rw [if_pos l1] at s
  obtain ⟨h,i,j,o,k⟩ := subsetSpan hi (.inr ⟨h1,h2,h3⟩)
  have no : 9 ∉ subspace (labelsAt B 7) := by
    generalize labelsAt B 7 = M at hi h1 h2 h3 ⊢
    match M with
    | [] => simp [subspace]
    | [x] | [x,y] | [x,y,z] =>
      simp only [subspace,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
        List.mem_cons,List.not_mem_nil,V] at h1 h2 h3 ⊢
      bv_decide
    | _::_::_::_::_ => simp at hi
  rw [if_neg no] at k
  let R : List V := [30,61,107,71,h,i,j,p,q,r]
  have each (i : Nat) (b : i ∈ [3,11,19,27]) (z : V) (t : down (pull B i) = z) (nz : z ≠ 0) :
      z ∈ (side B).map down := t ▸ atSingle nd (fun l => nz (t.symm.trans l))
        (fun _ m => single i b _ (f.src m))
  have inc (j) : labelsAt B j ⊆ (side B).map down := by
    intro x r;obtain ⟨p,m,rfl⟩ := List.mem_map.mp r
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mp m).1)
  have sub : R ⊆ (side B).map down := List.cons_subset.mpr
    ⟨each _ (by decide) _ u (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ v (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ x (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ y (by decide),List.append_subset.mpr ⟨o.trans (inc 7),t.trans (inc 2)⟩⟩⟩⟩⟩
  obtain ⟨rd,free⟩ := separateAll _ _ _ _ _ _ _ _ _ w k s
  have len : 10 ≤ B.length := by
    have y := subLen rd sub
    simpa only [List.length_map,side,List.length_cons,List.length_nil] using y
  apply Nat.le_of_not_gt; intro sm
  obtain ⟨L,tm,clk,size,all⟩ := time f.run (by omega) init
  have present : R ⊆ L := by
    intro x y
    obtain ⟨z,d,rfl⟩ := List.mem_map.mp (sub y)
    exact (all _ (f.out d)).resolve_right (free _ y)
  obtain ⟨z1,z2,ord,sol⟩ := pad clk (by omega) rd rfl present List.mem_cons_self
  exact impossible _ _ _ _ _ _ _ _ _ _ _ (tm 30) (tm 61) (tm 107) (tm 71) (tm h) (tm i) (tm j)
    (tm p) (tm q) (tm r) (tm z1) (tm z2) w k s ord sol
end MC.Cut.Strip.Supply
