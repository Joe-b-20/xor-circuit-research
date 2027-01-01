import ColorTriangle
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {Q W U : Word} {x y h : Mask}

def holes (t : Bool) (gs : List Gate) (Q : Word) :=
  (ordered Q Q).filter fun p => decide (¬ Five.Link t gs p.1 p.2)

theorem holeMem (d : Q.Nodup) {p : Mask × Mask} :
    p ∈ holes t gs Q ↔ Five.Hole t gs Q p := by
  simp only [holes,List.mem_filter,orderMem d,decide_eq_true_eq,Five.Hole,ne_comm (a:=p.2),and_assoc]

theorem holeCount (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (holes t gs (absent t gs)).length + (usedPairs t gs (helpers t gs)).length ≤
      (absent t gs).length * ((absent t gs).length-1) := by
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have i {p : Mask × Mask} (m : p ∈ usedPairs t gs (helpers t gs)) :
      p ∈ ordered (absent t gs) (absent t gs) ∧ Five.Link t gs p.1 p.2 := by
    obtain ⟨j,mj,r⟩ := List.mem_flatMap.mp m
    have k : (missLinks t gs j).Nodup := d.filter _
    obtain ⟨a,b,c⟩ := (orderMem k).mp r
    obtain ⟨ma,u⟩ := linkMem.mp a
    obtain ⟨mb,v⟩ := linkMem.mp b
    exact ⟨(orderMem d).mpr ⟨ma,mb,c⟩,j,mj,u,v⟩
  have n : (holes t gs (absent t gs) ++ usedPairs t gs (helpers t gs)).Nodup := by
    refine List.nodup_append.mpr ⟨(orderND d d).filter _,Five.usedND wf fr t,?_⟩
    intro p m q j eq
    subst q
    exact ((holeMem d).mp m).2.2.2 (i j).2
  rw [← List.length_append,← orderSize]
  exact subLen n (fun _ m => (List.mem_append.mp m).elim
    (fun v => (List.mem_filter.mp v).1) (fun v => (i v).1))

theorem remove (d : Q.Nodup) (m : x ∈ Q) (w : W.Nodup) (s : W ⊆ Q)
    (o : x ∉ W) (no : ∀ y ∈ W, ¬ Five.Link t gs x y) :
    2*W.length + (holes t gs (Q.erase x)).length ≤ (holes t gs Q).length := by
  let R := holes t gs (Q.erase x)
  let A := W.map fun y => (x,y)
  let B := W.map fun y => (y,x)
  have n : (A ++ B ++ R).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨w.map _ (fun a b c e => c (Prod.mk.inj e).2),
      w.map _ (fun a b c e => c (Prod.mk.inj e).1),?_⟩,
      (orderND (d.erase _) (d.erase _)).filter _,?_⟩
    · intro p i q j eq
      obtain ⟨a,u,rfl⟩ := List.mem_map.mp i
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp j
      exact o ((Prod.mk.inj eq).2 ▸ u)
    intro p i q j eq
    subst q
    obtain ⟨a,b,_⟩ := (holeMem (d.erase x)).mp j
    rcases List.mem_append.mp i with i|i
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
      exact d.not_mem_erase a
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp i
    exact d.not_mem_erase b
  have k : A ++ B ++ R ⊆ holes t gs Q := by
    intro p i
    apply (holeMem d).mpr
    rcases List.mem_append.mp i with i|i
    · rcases List.mem_append.mp i with i|i
      · obtain ⟨b,u,rfl⟩ := List.mem_map.mp i
        exact ⟨m,s u,fun e => o ((show b = x from e.symm) ▸ u),no b u⟩
      obtain ⟨b,u,rfl⟩ := List.mem_map.mp i
      exact ⟨s u,m,fun e => o ((show b = x from e) ▸ u),fun v => no b u v.sym⟩
    obtain ⟨a,b,c⟩ := (holeMem (d.erase x)).mp i
    exact ⟨List.mem_of_mem_erase a,List.mem_of_mem_erase b,c⟩
  have u := subLen n k
  simp only [A,B,R,List.length_append,List.length_map] at u
  omega

def misses (t : Bool) (gs : List Gate) (W : Word) (x : Mask) :=
  W.filter fun y => !decide (Five.Link t gs x y)

theorem block (d : Q.Nodup) (w : W.Nodup) (s : W ⊆ Q)
    (n : U.Nodup) (i : U ⊆ Q) (o : ∀ x ∈ U, x ∉ W) :
    2 * (U.map fun x => (misses t gs W x).length).sum ≤ (holes t gs Q).length := by
  induction U generalizing Q with
  | nil => simp
  | cons x U ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp i
    have v := remove (t:=t) (gs:=gs) d a (w.filter (fun y => !decide (Five.Link t gs x y)))
      (fun _ j => s (List.mem_filter.mp j).1)
      (fun j => o x List.mem_cons_self (List.mem_filter.mp j).1)
      (fun _ j => by have := (List.mem_filter.mp j).2;simpa using this)
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    have k := ih (d.erase x) (fun y j => (List.mem_erase_of_ne
      (show y ≠ x from fun e => o x List.mem_cons_self (e ▸ j))).mpr (s j)) q
      (fun y j => (List.mem_erase_of_ne (show y ≠ x from fun e => p (e ▸ j))).mpr (b j))
      (fun y j => o y (List.mem_cons_of_mem _ j))
    rw [List.map_cons,List.sum_cons]
    unfold misses at *
    omega

theorem minimumSum {f : Mask → Nat} {k : Nat} (a : ∀ x ∈ U, k ≤ f x) :
    k*U.length ≤ (U.map f).sum ∧
    ((U.map f).sum ≤ k*U.length → ∀ x ∈ U, f x = k) := by
  induction U with
  | nil => simp
  | cons x U ih =>
    have l := a x List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun y i => a y (List.mem_cons_of_mem _ i))
    rw [List.length_cons,Nat.mul_succ,List.map_cons,List.sum_cons]
    refine ⟨by omega,?_⟩
    intro h y m
    rcases List.mem_cons.mp m with rfl|m
    · omega
    exact c (by omega) y m

theorem atSix (wf : wellFormed gs) (fr : Fresh gs) (s : Strict t gs)
    (sub : Q ⊆ absent t gs) (d : Q.Nodup) (six : 6 ≤ Q.length) :
    2*(Q.length-4) ≤ (holes t gs Q).length := by
  have no : ¬ Five.Clique t gs Q := by
    intro k
    obtain ⟨h,m,p⟩ := Five.five_block wf fr sub d k (by omega)
    have l : Q ⊆ missLinks t gs h := fun _ i => linkMem.mpr ⟨sub i,p _ i⟩
    have := subLen d l
    have := (s.1 _ m).2
    unfold degree uCount at this
    omega
  obtain ⟨L,n,i,u⟩ := Five.deficits wf fr sub d no
  exact Nat.le_trans u (subLen n (fun _ j => (holeMem d).mpr (i _ j)))
end
end MC.Dense
