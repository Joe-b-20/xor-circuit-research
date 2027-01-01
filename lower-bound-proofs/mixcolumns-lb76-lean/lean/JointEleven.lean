import JointSlots
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {S H J : Word} {F : List Gate} {g p : Gate}

theorem sameEquation (h : Hit g p) : eqn g ⊆ eqn p ∧ eqn p ⊆ eqn g := by
  obtain ⟨a,b,c⟩ := h
  simp only [eqn,List.cons_subset,List.nil_subset,and_true,List.mem_cons,
    List.not_mem_nil,or_false,val] at *
  bv_decide

-- Count each XOR equation at most once, independently of the ordering
-- of the two parents or which vertex of the triangle is the result.
theorem countSlots {P : Gate → Bool} {C : List Gate} (w : wellFormed F) (r : Fresh F)
    (u : ∀ g ∈ F, P g → ∃ p ∈ C, Hit g p) : (F.filter P).length ≤ C.length := by
  induction F generalizing C with
  | nil => simp
  | cons g F ih =>
    obtain ⟨_,v⟩ := wf_cons.mp w
    have h := fun x m => u x (List.mem_cons_of_mem _ m)
    rw [List.filter_cons]
    split
    next a =>
      obtain ⟨p,q,d⟩ := u _ List.mem_cons_self a
      have b : (F.filter P).length ≤ (C.erase p).length := by
        apply ih v r.2
        intro k m z
        obtain ⟨t,l,e⟩ := h k m z
        refine ⟨t,(List.mem_erase_of_ne ?_).mpr l,e⟩
        intro eq
        subst t
        have s : val g ∈ eqn k := (sameEquation e).2 ((sameEquation d).1 (by simp [eqn]))
        exact r.1 (allWires v m s)
      rw [List.length_erase_of_mem q] at b
      have := List.length_pos_of_mem q
      rw [List.length_cons];omega
    exact ih v r.2 h

def region (J : Word) (g : Gate) := J.contains (val g) && low (val g) != 0
def area (J : Word) (F : List Gate) := (F.filter (region J)).length

theorem separate {T A : Word} (d : T.Nodup) (e : A.Nodup) (s : T ⊆ A) :
    T.length + (A.filter fun x => !T.contains x).length = A.length := by
  have m : (A.filter T.contains).length = T.length := by
    apply Nat.le_antisymm
    · exact subLen (e.filter _) (fun _ v => List.contains_iff_mem.mp (List.mem_filter.mp v).2)
    exact subLen d fun _ v => List.mem_filter.mpr ⟨s v,List.contains_iff_mem.mpr v⟩
  rw [←m]
  clear s m d e
  induction A with
  | nil => simp
  | cons y A ih =>
    simp only [List.filter_cons]
    cases T.contains y <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem pieces (H : Word) (h : H.length ≤ 3) : (pairsOf H).length ≤ 3 := by
  match H with
  | [] | [_] | [_,_] | [_,_,_] => simp [pairsOf]
  | _::_::_::_::_ => simp at h

theorem counted (w : wellFormed F) (r : Fresh F) (s : Sealed J F)
    (sub : J ⊆ wires F) (out : goals ⊆ J) (b : spans (diagIn J)) :
    11 ≤ area J F := by
  obtain ⟨E,l,u⟩ := basis b
  let T := E ++ goals
  let S := T ++ units
  have h : T.length = 7 ∧ T.Nodup ∧ (∀ x ∈ T, x ∉ inputs) ∧ good S := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,and_assoc] at u
    exact ⟨u.1,u.2.1,fun x m => by simpa using (u.2.2.1 x m),u.2.2.2⟩
  obtain ⟨len,d,non,v⟩ := h
  let A := (F.filter (region J)).map val
  let H := A.filter (fun x => !T.contains x)
  have nd : A.Nodup := List.Nodup.sublist (List.filter_sublist.map val)
    (List.nodup_append.mp (wiresND r)).1
  have gen {x : Mask} (a : x ∈ J) (n : low x ≠ 0) (t : x ∉ inputs) : x ∈ A := by
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp (sub a)).resolve_right t)
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr a,bne_iff_ne.mpr n⟩⟩,rfl⟩
  have z : T ⊆ A := by
    intro x m
    have y : x ∈ S := List.mem_append.mpr (.inl m)
    exact gen ((List.mem_append.mp m).elim (@l _) (@out _)) (properties v y y).1 (non _ m)
  have k : ∀ x ∈ H, low x ≠ 0 := by
    intro x m
    obtain ⟨g,y,rfl⟩ := List.mem_map.mp (List.mem_filter.mp m).1
    exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp y).2).2
  have small : area J F ≤ (slots S H).length := by
    apply countSlots w r
    intro g m p
    obtain ⟨a,t⟩ := Bool.and_eq_true_iff.mp p
    have i := List.contains_iff_mem.mp a
    have y : ∀ x ∈ eqn g, x ∈ J := by
      intro x q
      obtain ⟨b,c⟩ := s _ m i
      simp [eqn] at q;rcases q with rfl|rfl|rfl <;> assumption
    have diff : g.1 ≠ val g ∧ g.2 ≠ val g := by
      clear y i a t p l sub out b z k nd gen
      induction F with
      | nil => contradiction
      | cons h F ih =>
        obtain ⟨⟨a1,a2⟩,v1⟩ := wf_cons.mp w
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨fun e => r.1 (e ▸ a1),fun e => r.1 (e ▸ a2)⟩
        exact ih v1 r.2 (fun _ q => s _ (List.mem_cons_of_mem _ q)) m
    refine hits v (bne_iff_ne.mp t) diff ?_ k
    intro x q
    by_cases zero : low x = 0
    · exact .inl zero
    by_cases a1 : x ∈ inputs
    · have a2 : inputs.all fun y => low y == 0 || units.contains y := by native_decide
      have a3 := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp a2 x a1)).resolve_left
        (fun y => zero (beq_iff_eq.mp y))
      exact .inr (.inl (List.mem_append.mpr (.inr (List.contains_iff_mem.mp a3))))
    by_cases a2 : x ∈ T
    · exact .inr (.inl (List.mem_append.mpr (.inl a2)))
    exact .inr (.inr (List.mem_filter.mpr ⟨gen (y _ q) zero a1,by simp [a2]⟩))
  have n : T.length + H.length = area J F := by
    have a := separate d nd z
    change T.length + H.length = A.length at a
    rw [show A.length = area J F from List.length_map _] at a
    exact a
  have cap := available v k
  apply Nat.le_of_not_gt
  intro c
  have i := pieces H (by omega)
  omega
#print axioms MC.Cut.Strip.Joint.counted
end MC.Cut.Strip.Joint
