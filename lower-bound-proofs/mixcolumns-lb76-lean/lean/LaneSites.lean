import LanePair
import NoConflict
import NextCheck
import Land
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 320000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {A B : Diagram} {j : Nat}

theorem apart (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1)
    (a : A ∈ atlas t) (u : Live t gs A) (b : B ∈ atlas t) (v : Live t gs B) :
    A.1 ≠ prevSite t B.1 := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp (nextOK t) _ a) _ b
  simp only [testPair,Bool.or_eq_true,bne_iff_ne] at k
  exact (k.resolve_right (noClash wf fr u v)).resolve_right (noExcess r u v)

theorem grid (t : Bool) : ∀ j ∈ lanes t, j ∈ sites t ∧ prevSite t j ∈ sites t ∧
    ∀ k ∈ lanes t, prevSite t j = prevSite t k → j = k := by
  cases t <;> native_decide

theorem ground (a : A ∈ atlas t) (u : Live t gs A) :
    A.1 ∈ lanes t ∧ ∃ h ∈ helpers t gs, site t h = prevSite t A.1 ∧ rCount t gs h = 2 := by
  have all := landOK t
  unfold land at all
  dsimp only at all
  rw [Bool.and_eq_true] at all
  have g := List.all_eq_true.mp all.2 _ a
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp g
  obtain ⟨p,i,k⟩ := List.any_eq_true.mp e
  obtain ⟨s,f⟩ := Bool.and_eq_true_iff.mp k
  obtain ⟨n,w⟩ := u.2.2 _ i
  exact ⟨List.contains_iff_mem.mp d,_,(neighborOK n).1,beq_iff_eq.mp f,
    (clusterSize t gs A.2.1 p.1).symm.trans (w.length_eq.symm.trans (beq_iff_eq.mp s))⟩

def Used (t : Bool) (gs : List Gate) (j : Nat) :=
  ∃ A ∈ atlas t, Live t gs A ∧ (A.1 = j ∨ prevSite t A.1 = j)

theorem notBoth (wf : wellFormed gs) (fr : Fresh gs) {h k : Mask}
    (a : Rich t gs h) (b : Rich t gs k) (ne : h ≠ k) (i : site t h = j) (v : site t k = j) :
    ¬ Used t gs j := by
  obtain ⟨mark,rep⟩ := pairRule wf fr a b ne i v
  rintro ⟨A,g,u,d|d⟩
  · rw [← d] at mark;exact mark _ u.1 u.2.1
  rw [← d] at rep
  obtain ⟨w,m,y,z⟩ := (ground g u).2
  rcases rep w m y (by omega) with eq | eq
  · have := a.2;rw [eq,this] at z;exact (by decide : (3:Nat) ≠ 2) z
  have := b.2;rw [eq,this] at z;exact (by decide : (3:Nat) ≠ 2) z

def targets (t : Bool) (gs : List Gate) :=
  (lanes t).filter fun j => decide (∃ l ∈ absent t gs, Detect t gs l (marker t j) ∧
    ∃ A ∈ atlas t, Live t gs A ∧ A.1 = j)

theorem targetsEnough (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (saturated t gs (absent t gs)).length ≤ (targets t gs).length := by
  have n : (saturated t gs (absent t gs)).Nodup := ((evenND fr).filter _).filter _
  apply numberBy n (fun l j => l ∈ absent t gs ∧ Detect t gs l (marker t j))
  · intro l m
    obtain ⟨i,s⟩ := List.mem_filter.mp m
    obtain ⟨A,a,rfl,u⟩ := atlasComplete wf fr i (of_decide_eq_true s)
    exact ⟨A.1,List.mem_filter.mpr ⟨(ground a u).1,
      decide_eq_true ⟨_,i,u.2.1,A,a,u,rfl⟩⟩,i,u.2.1⟩
  exact fun _ _ _ _ _ x y => identified wf fr x.1 x.2 y.2

def reserve (t : Bool) (gs : List Gate) := targets t gs ++ (targets t gs).map (prevSite t)

theorem reserved (wf : wellFormed gs) (fr : Fresh gs) (r : overflowAt t gs ≤ 1) :
    (reserve t gs).Nodup ∧ reserve t gs ⊆ sites t ∧
    ∀ j ∈ reserve t gs, Used t gs j := by
  have get (x) (i : x ∈ targets t gs) : x ∈ lanes t ∧ ∃ A ∈ atlas t, Live t gs A ∧ A.1 = x := by
    obtain ⟨m,k⟩ := List.mem_filter.mp i
    obtain ⟨_,_,_,a⟩ := of_decide_eq_true k
    exact ⟨m,a⟩
  have n : (targets t gs).Nodup := (show (lanes t).Nodup by cases t <;> decide).filter _
  have nd (L : List Nat) (sub : L ⊆ targets t gs) (d : L.Nodup) :
      (L.map (prevSite t)).Nodup := by
    induction L with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨i,s⟩ := List.cons_subset.mp sub
      obtain ⟨nx,k⟩ := List.nodup_cons.mp d
      refine List.nodup_cons.mpr ⟨?_,ih s k⟩
      intro m
      obtain ⟨y,j,e⟩ := List.mem_map.mp m
      have yx := (grid t y (get _ (s j)).1).2.2 x (get _ i).1 e
      exact nx (yx ▸ j)
  have all (x) (m : x ∈ reserve t gs) : x ∈ sites t ∧ Used t gs x := by
    rcases List.mem_append.mp m with a|b
    · obtain ⟨k,A,i,u,e⟩ := get _ a
      exact ⟨(grid t _ k).1,A,i,u,.inl e⟩
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp b
    obtain ⟨k,A,i,u,e⟩ := get _ j
    exact ⟨(grid t _ k).2.1,A,i,u,.inr (congrArg _ e)⟩
  refine ⟨List.nodup_append.mpr ⟨n,nd _ (List.Subset.refl _) n,?_⟩,
    fun _ m => (all _ m).1,fun _ m => (all _ m).2⟩
  intro x i y j
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp j
  obtain ⟨_,A,a,u,rfl⟩ := get _ i
  obtain ⟨_,B,b,v,rfl⟩ := get _ m
  exact apart wf fr r a u b v
end
#print axioms MC.Lane.apart
end MC.Lane
