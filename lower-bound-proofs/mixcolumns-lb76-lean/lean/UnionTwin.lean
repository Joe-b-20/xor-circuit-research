import UnionBits
import UnionTotal
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2300000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {i : Nat} {h k : Mask}

private theorem sub (p : Duality t F T U) (d e : Test)
    (h : ∀ z, d z = true → e z = true) : mass (!t) T d ≤ mass (!t) T e := by
  rw [p.bill,p.bill]
  clear p
  induction U with
  | nil => exact Nat.le_refl _
  | cons x U ih =>
    rw [List.filter_cons,List.filter_cons]
    split
    next v => rw [if_pos (h x v),List.length_cons,List.length_cons];omega
    split
    · rw [List.length_cons];omega
    exact ih

private theorem threeWay {L : Packet} {A B C : Word} (v : L.Perm [A,B,C])
    (z : Mask) (r : responds t L z) :
    join (test3 t A B C) (join (test3 t B C A) (test3 t C A B)) z := by
  obtain ⟨x,i,q⟩ := List.any_eq_true.mp r
  obtain ⟨y,j,s⟩ := List.any_eq_true.mp q
  have a := v.mem_iff.mp i
  have b := v.mem_iff.mp j
  simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    unfold join test3 <;> unfold test2 at * <;> bv_decide

theorem six (p : Duality t F T U) (a : Rich t F h) :
    mass (!t) T (responds t (bucket t h)) ≤ 6 := by
  obtain ⟨A,B,C,v,x,y,z⟩ := three p a
  have m := sub p (responds t (bucket t h)) _ (threeWay v)
  have u := sumUnion p (test3 t B C A) (test3 t C A B)
  have w := sumUnion p (test3 t A B C) (join (test3 t B C A) (test3 t C A B))
  omega

theorem twelve (p : Duality t F T U) (s : Twins t F h k) :
    mass (!t) T (project (site t h)).lit ≤ 12 := by
  have a := six p s.left
  have b := six p s.right
  have d := sumUnion p (responds t (bucket t h)) (responds t (bucket t k))
  have m := sub p (project (site t h)).lit (join (responds t (bucket t h)) (responds t (bucket t k)))
    (fun z v => Bool.or_eq_true_iff.mpr (covered p s z v))
  omega

theorem force (p : Duality t F T U) (r : 2 ≤ pop t F i) :
    mass (!t) T (project i).lit = 12 ∧ (project i).erased T = 0 ∧ (project i).mixed T = 8 ∧
    (project i).Exact T (patterns i) := by
  obtain ⟨h,k,s,e⟩ := (perPosition p i).2 r
  have a := twelve p s
  have b := located p.ok.1 p.fr s.left
  rw [e] at a b
  have j : ∀ j ∈ sites t, j < 8 := by cases t <;> native_decide
  have i8 := j i b
  have f : floorAt t i = 12 := by rw [floorAt,if_pos (List.contains_iff_mem.mpr b)]
  obtain ⟨n,q⟩ := stripePrice p i8
  rw [f] at q
  exact ⟨by omega,by omega,by omega,stripeExact p i8 (by omega)⟩
#print axioms MC.Footprint.force
end MC.Footprint
