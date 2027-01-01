import JointBasis
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {S H : Word} {x y z : Mask} {g : Gate}

theorem properties (v : good S) (a : x ∈ S) (b : y ∈ S) :
    low x ≠ 0 ∧ (x = y ∨ low x ≠ low y) ∧ x ^^^ y ∉ S ∧
    (low (x ^^^ y) ≠ 0 → (choices S (x ^^^ y)).length ≤ 2) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp v
  have k := List.all_eq_true.mp (Bool.and_eq_true_iff.mp l).1 _ (List.mem_map_of_mem a)
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp r _ a)).2 _ b
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,Bool.not_eq_true',
    decide_eq_true_eq] at h
  exact ⟨bne_iff_ne.mp k,h.1.1,by simpa using h.1.2,fun t => h.2.resolve_left t⟩

theorem choiceBound (v : good S) (n : low x ≠ 0) : (choices S x).length ≤ 2 := by
  by_cases pair : ∃ y ∈ S, x ^^^ y ∈ S
  · obtain ⟨y,a,b⟩ := pair
    have k := (properties v b a).2.2.2
    rw [show x ^^^ y ^^^ y = x by bv_decide] at k
    exact k n
  have e : choices S x = S.filter (fun y => low y == low x) := by
    apply List.filter_congr
    intro y a
    have k : x ^^^ y ∉ S := fun b => pair ⟨_,a,b⟩
    simp [k]
  rw [e]
  by_cases u : ∃ y ∈ S, low y = low x
  · obtain ⟨y,a,h⟩ := u
    have c := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 _ a)).1
    rw [← h];exact Nat.le_trans (of_decide_eq_true c) (by decide)
  have z : S.filter (fun y => low y == low x) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro y m
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    exact u ⟨_,a,beq_iff_eq.mp b⟩
  rw [z];decide

def pairsOf : Word → List Gate
  | [] => []
  | h::H => H.map (Prod.mk h) ++ pairsOf H
def slots (S H : Word) :=
  (H.flatMap fun h => (choices S h).map (Prod.mk h)) ++ pairsOf H

theorem available (v : good S) (u : ∀ h ∈ H, low h ≠ 0) :
    (slots S H).length ≤ 2*H.length + (pairsOf H).length := by
  rw [slots,List.length_append]
  apply Nat.add_le_add_right
  induction H with
  | nil => simp
  | cons h H ih =>
    have e := choiceBound v (u _ List.mem_cons_self)
    have b := ih (fun _ a => u _ (List.mem_cons_of_mem _ a))
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons];omega

theorem twoHelpers (a : x ∈ H) (b : y ∈ H) (n : x ≠ y) :
    (x,y) ∈ pairsOf H ∨ (y,x) ∈ pairsOf H := by
  induction H with
  | nil => contradiction
  | cons w H ih =>
    rcases List.mem_cons.mp a with rfl|t
    · exact .inl (List.mem_append.mpr (.inl (List.mem_map_of_mem
        ((List.mem_cons.mp b).resolve_left (Ne.symm n)))))
    rcases List.mem_cons.mp b with rfl|r
    · exact .inr (List.mem_append.mpr (.inl (List.mem_map_of_mem t)))
    exact (ih t r).imp (fun m => List.mem_append.mpr (.inr m))
      (fun m => List.mem_append.mpr (.inr m))

def Available (S H : Word) (x : Mask) := low x = 0 ∨ x ∈ S ∨ x ∈ H
def Hit (g p : Gate) := p.1 ≠ p.2 ∧ p.1 ∈ eqn g ∧ p.2 ∈ eqn g

theorem needHelper (v : good S) (n : low (val g) ≠ 0)
    (d : g.1 ≠ val g ∧ g.2 ≠ val g)
    (u : ∀ x ∈ eqn g, Available S H x) : ∃ x ∈ eqn g, x ∈ H := by
  apply Classical.byContradiction
  intro a
  have h : ∀ x ∈ eqn g, low x = 0 ∨ x ∈ S := fun x m =>
    (u x m).imp_right (fun c => c.resolve_right (fun b => a ⟨x,m,b⟩))
  have w := (h (val g) (by simp [eqn])).resolve_left n
  rcases h g.1 (by simp [eqn]) with l|l <;> rcases h g.2 (by simp [eqn]) with r|r
  · unfold low val at *;bv_decide
  · have q := (properties v r w).2.1.resolve_left d.2
    unfold low val at *;bv_decide
  · have q := (properties v l w).2.1.resolve_left d.1
    unfold low val at *;bv_decide
  exact (properties v l r).2.2.1 w

theorem hits (v : good S) (n : low (val g) ≠ 0) (d : g.1 ≠ val g ∧ g.2 ≠ val g)
    (u : ∀ x ∈ eqn g, Available S H x) (k : ∀ h ∈ H, low h ≠ 0) :
    ∃ p ∈ slots S H, Hit g p := by
  obtain ⟨x,a,b⟩ := needHelper v n d u
  have o := k x b
  have nd : g.1 ≠ g.2 := by unfold low val at n;bv_decide
  have t : ∃ y z, y ∈ eqn g ∧ z ∈ eqn g ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ^^^ y = z := by
    simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl
    · exact ⟨g.2,val g,by simp [eqn],by simp [eqn],nd,d.1,d.2,rfl⟩
    · exact ⟨g.1,val g,by simp [eqn],by simp [eqn],Ne.symm nd,d.2,d.1,BitVec.xor_comm ..⟩
    exact ⟨g.1,g.2,by simp [eqn],by simp [eqn],Ne.symm d.1,Ne.symm d.2,nd,
      by unfold val;bv_decide⟩
  obtain ⟨y,z,m,l,e,f,w,t⟩ := t
  have takeTwo {r} (a1 : r ∈ eqn g) (a2 : x ≠ r) (a3 : r ∈ H) :
      ∃ p ∈ slots S H, Hit g p := by
    rcases twoHelpers b a3 a2 with j|j
    · exact ⟨_,List.mem_append.mpr (.inr j),a2,a,a1⟩
    exact ⟨_,List.mem_append.mpr (.inr j),Ne.symm a2,a1,a⟩
  have takeOne {r} (a1 : r ∈ eqn g) (a2 : x ≠ r) (a3 : r ∈ S)
      (a4 : low r = low x ∨ (x ^^^ r ∈ S ∧ r < x ^^^ r)) :
      ∃ p ∈ slots S H, Hit g p := by
    have c : r ∈ choices S x := List.mem_filter.mpr ⟨a3,by simpa using a4⟩
    exact ⟨(x,r),List.mem_append.mpr (.inl (List.mem_flatMap.mpr
      ⟨_,b,List.mem_map.mpr ⟨_,c,rfl⟩⟩)),a2,a,a1⟩
  have t' : x ^^^ z = y := by bv_decide
  rcases u y m with r|r|r
  · rcases u z l with s|s|s
    · unfold low at *;bv_decide
    · exact takeOne l f s (.inl (by unfold low at *;bv_decide))
    exact takeTwo l f s
  · rcases u z l with s|s|s
    · exact takeOne m e r (.inl (by unfold low at *;bv_decide))
    · by_cases lt : y < z
      · exact takeOne m e r (.inr (by rw [t];exact ⟨s,lt⟩))
      exact takeOne l f s (.inr (by rw [t'];exact ⟨r,by bv_decide⟩))
    exact takeTwo l f s
  exact takeTwo m e r
end MC.Cut.Strip.Joint
