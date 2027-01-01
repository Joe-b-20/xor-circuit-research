import ReuseBound
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 6000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {e : Mask}

theorem repListed (p : Represents gs (core t) e) : e ∈ listed t gs := by
  obtain ⟨x,mx,y,my,eq,g,m,pg⟩ := p
  have oe : oddMask e = false := by rw [eq,odd_additive _ _,boundary_odd _ _ mx,boundary_odd _ _ my];rfl
  have no : e ∉ core t := fun j => by rw [boundary_odd _ _ j] at oe;contradiction
  have n := (pg.filter (core t).contains).length_eq
  have a : bb t g = true := by
    simp only [bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB]
    by_cases i : g.1 ∈ core t <;> by_cases j : g.2 ∈ core t <;> by_cases k : val g ∈ core t <;>
      simp [eqn,i,j,k,mx,my,no] at n ⊢
  refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,a⟩,?_⟩
  obtain ⟨u,v,mu,mv,_,w,_⟩ := makeEntry t g a
  exact ((w e (pg.mem_iff.mpr (by simp))).resolve_left (fun s => no (s.symm ▸ mu))
    |>.resolve_left (fun s => no (s.symm ▸ mv))).symm

def isFull (r _ : Nat) : Int := if r = 3 then 1 else 0

theorem fullBudget (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    3 * stat t gs isFull ≤ ((listed t gs).length : Int) := by
  let H := fullN t gs (helpers t gs)
  have d : H.Nodup := ((ndOdd fr).filter _).filter _
  have a : ∀ h ∈ H, Full gs (core t) h := by
    intro h m
    obtain ⟨i,j⟩ := List.mem_filter.mp m
    exact (repLimit wf fr i).2 (of_decide_eq_true j)
  have v := three_per_full wf fr d a (fun e p => repListed p)
  have len (L : Word) : total t gs L isFull = ((fullN t gs L).length : Int) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [total_cons,ih]
      simp only [fullN,List.filter_cons,isFull,decide_eq_true_eq]
      split <;> simp <;> omega
  unfold stat
  rw [len]
  change 3 * (H.length : Int) ≤ _
  omega

theorem onEngaged (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    let A : Int := (engaged t gs (absent t gs)).length
    let q : Int := (absent t gs).length
    let Z := stat t gs weightedU
    let K : Int := ((absent t gs).flatMap (bill t)).length
    Z ≤ 3*A ∧ Z ≤ 2*A + capacity t ∧ K ≤ wide t * (q-A) := by
  have aux (Q : Word) (s : Q ⊆ absent t gs) :
      let A : Int := (engaged t gs Q).length
      let Z := volume t gs (helpers t gs) Q
      Z ≤ 3*A ∧ Z ≤ 2*A + (saturated t gs Q).length ∧
      ((Q.flatMap (bill t)).length : Int) ≤ wide t * ((Q.length : Int)-A) := by
    induction Q with
    | nil => simp [volume,engaged,saturated]
    | cons x Q ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      specialize ih b
      dsimp only at ih ⊢
      have changeZ : volume t gs (helpers t gs) (x::Q) =
          localZ t gs x + volume t gs (helpers t gs) Q := by simp [volume,localZ,related,neighbors]
      have z : localZ t gs x ≤ 3 := by
        have v := perLabel wf fr a
        dsimp only at v;unfold localZ;omega
      have sat : saturated t gs (x::Q) =
          if localZ t gs x = 3 then x::saturated t gs Q else saturated t gs Q := by
        simp [saturated,List.filter_cons]
      have eng : engaged t gs (x::Q) =
          if neighbors t gs x ≠ [] then x::engaged t gs Q else engaged t gs Q := by
        simp [engaged,List.filter_cons]
      rw [sat,eng,changeZ,List.flatMap_cons,List.length_append,List.length_cons]
      by_cases h : neighbors t gs x = []
      · have k : localZ t gs x = 0 := by rw [localZ,h];rfl
        have lim := capBill t x
        rw [k,if_neg (show ¬ neighbors t gs x ≠ [] by simp [h]),if_neg (by decide)]
        cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false] at ih lim ⊢ <;> omega
      rw [if_pos h,(sixClaims wf fr a).2 h,List.length_nil,List.length_cons]
      split <;> cases t <;> simp only [wide,if_true,Bool.false_eq_true,if_false,List.length_cons] at ih ⊢ <;> omega
  have u := aux _ (List.Subset.refl _)
  dsimp only at u ⊢
  rw [distribute] at u
  have h := saturationCap wf fr t
  unfold stat
  exact ⟨u.1,by omega,u.2.2⟩

end
end MC.Reverse
