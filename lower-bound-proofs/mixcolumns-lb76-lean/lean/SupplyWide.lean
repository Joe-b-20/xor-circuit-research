import SupplyResult
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 120000000
set_option maxRecDepth 50000
def wide : List V := [1,2,4,8,0,16,32,48,64,80,96,112]
theorem noEleven (h i j p q r x : V) (u v w d e f k l m n s : T)
    (mixed : ok3 Twelve.diag h i j) (low : ok3 lower p q r)
    (o : works wide [(30,u),(61,v),(107,w),(71,d),(h,e),(i,f),(j,k),
         (p,l),(q,m),(r,n),(x,s)]) : False := by
  simp only [ok3,lower,Twelve.diag,works,wide,T,V,List.all_cons,List.any_cons,
    List.all_nil,List.any_nil,List.contains_cons,List.contains_nil] at *
  bv_decide (config := {timeout := 300})
#print axioms noEleven
variable {I L R : List V} {t : V → T}
theorem padOne (k : Clock I L t) (n : L.length ≤ 11) (e : R.Nodup) (d : R.length = 10)
    (m : R ⊆ L) (u : 30 ∈ R) :
    ∃ x : V, works I ((R ++ [x]).map (ticked t)) := by
  let H := L.filter fun x => !R.contains x
  have z : H.length ≤ 1 := by have := partition e k.nd m;unfold H;omega
  have a : ∃ x : V, H ⊆ [x] ∧ [x] ⊆ L := by
    have l : H ⊆ L := fun _ v => (List.mem_filter.mp v).1
    have h := m u
    generalize H = S at z l ⊢
    match S with
    | [] => exact ⟨30,List.nil_subset _,by simpa using h⟩
    | [x] => exact ⟨x,List.Subset.refl _,l⟩
    | _::_::_ => simp at z
  obtain ⟨x,b,c⟩ := a
  refine ⟨x,encode k _ ?_ ?_⟩
  · intro v w
    apply List.mem_map_of_mem
    by_cases f : v ∈ R
    · exact List.mem_append.mpr (.inl f)
    exact List.mem_append.mpr (.inr (b (List.mem_filter.mpr ⟨w,by simp [f]⟩)))
  intro v w
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp w
  exact ⟨List.mem_append.mp h |>.elim (fun a => m a) (fun a => c a),rfl⟩

variable {A B : Board} {J : Word} {E : List Gate}
theorem separateWide (h i j p q r : V)
    (d : ok3 Twelve.diag h i j) (s : ok3 lower p q r) :
    let R := [30,61,107,71,h,i,j,p,q,r]
    R.Nodup ∧ ∀ x ∈ R, x ∉ wide := by
  simp only [List.forall_mem_cons]
  simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,
    List.not_mem_nil,wide,ok3,lower,Twelve.diag,V] at *
  bv_decide

theorem roomWide (f : Factor J (side A) A B E) (nd : (primary B).Nodup)
    (z : pattern A) (init : (side A).map down ⊆ wide)
    (single : ∀ i ∈ [3,11,19,27], ∀ x ∈ J, x.getLsbD i → x = unit i)
    (hi : (labelsAt B 7).length ≤ 3) (lo : (labelsAt B 2).length ≤ 3) :
    22 ≤ E.length + B.length := by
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
  obtain ⟨rd,free⟩ := separateWide _ _ _ _ _ _ k s
  have len : 10 ≤ B.length := by
    have y := subLen rd sub
    simpa only [List.length_map,side,List.length_cons,List.length_nil] using y
  apply Nat.le_of_not_gt; intro sm
  obtain ⟨L,tm,clk,size,all⟩ := time f.run (by omega) init
  have present : R ⊆ L := by
    intro x y
    obtain ⟨z,d,rfl⟩ := List.mem_map.mp (sub y)
    exact (all _ (f.out d)).resolve_right (free _ y)
  obtain ⟨z1,sol⟩ := padOne clk (by omega) rd rfl present List.mem_cons_self
  exact noEleven _ _ _ _ _ _ _ (tm 30) (tm 61) (tm 107) (tm 71) (tm h) (tm i) (tm j)
    (tm p) (tm q) (tm r) (tm z1) k s sol
end MC.Cut.Strip.Supply
