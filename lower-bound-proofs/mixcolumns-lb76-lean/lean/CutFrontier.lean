import CutLocal
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
variable {F T G : List Gate} {U : Word} {tag : Gate → Mask} {g : Gate}

def support (x : Mask) := positions.filter fun i => onSite i x
def bridges (F : List Gate) (tag : Gate → Mask) :=
  (F.filter fun g => !(stage F).contains (val g)).filter fun g => decide (2 ≤ weight (tag g))
theorem supportSize (x : Mask) : weight x = (support x).length := by
  unfold weight support
  generalize positions = s
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    simp only [onSite,bne_iff_ne,indicator,ne_eq];split <;> simp_all only [List.length_cons,Nat.zero_add,Nat.add_comm]

theorem visible {x : Mask} {i : Nat} (m : i ∈ support x) :
    i ∈ positions ∧ (project i).lit x := by
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  refine ⟨a,decide_eq_true ?_⟩
  intro v
  change x &&& stripe i = 0 at v
  apply bne_iff_ne.mp b
  have l := List.mem_range.mp a
  have h : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  unfold nib stripe at *
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

theorem shape (p : Duality false F T U) (eq : U = F.map tag) (n : lostCount false F tag = 0)
    (m : g ∈ F) (o : val g ∉ stage F) (t : 2 ≤ weight (tag g)) :
    ∃ i j, support (tag g) = [i,j] ∧ rect i j := by
  have pair {i j} (u : i ∈ support (tag g)) (v : j ∈ support (tag g)) (d : i ≠ j) :=
    pairRule p eq n m o (visible u).1 (visible v).1 d (visible u).2 (visible v).2
  have nd : (support (tag g)).Nodup := (show positions.Nodup by decide).filter _
  rw [supportSize] at t
  generalize support (tag g) = s at *
  match s with
  | [] | [_] => simp at t
  | i::j::s =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp nd
    have c : i ≠ j := fun h => u (by simp [h])
    have a := pair List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) c
    have no : s = [] := by
      cases s with
      | nil => rfl
      | cons k s =>
        have d : i ≠ k := fun h => u (by simp [h])
        have b := pair List.mem_cons_self (by simp : k ∈ i::j::k::s) d
        have l : j = k := by
          simp [rect] at a b
          rcases a with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;>
            rcases b with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
        exact ((List.nodup_cons.mp v).1 (by simp [l])).elim
    exact ⟨i,j,by rw [no],a⟩

theorem bridgeCount (p : Duality false F T U) (eq : U = F.map tag)
    (n : lostCount false F tag = 0) :
    spill (stage F) F tag = (bridges F tag).length ∧
    ∀ g ∈ bridges F tag, ∃ i j, support (tag g) = [i,j] ∧ rect i j := by
  have h : ∀ g ∈ F.filter (fun g => !(stage F).contains (val g)), 2 ≤ weight (tag g) →
      ∃ i j, support (tag g) = [i,j] ∧ rect i j := by
    intro g r
    obtain ⟨u,v⟩ := List.mem_filter.mp r
    exact shape p eq n u (by simpa using v)
  refine ⟨?_,fun g m => h g (List.mem_filter.mp m).1 (of_decide_eq_true (List.mem_filter.mp m).2)⟩
  unfold spill bridges
  generalize F.filter (fun g => !(stage F).contains (val g)) = s at *
  induction s with
  | nil => rfl
  | cons g s ih =>
    have z := ih fun j m => h _ (List.mem_cons_of_mem _ m)
    rw [List.map_cons,List.sum_cons,z,List.filter_cons]
    split
    next k =>
      obtain ⟨i,j,a,_⟩ := h g List.mem_cons_self (of_decide_eq_true k)
      rw [supportSize,a,List.length_cons,List.length_cons,List.length_nil,List.length_cons];omega
    next k => have w := of_decide_eq_false (Bool.eq_false_iff.mpr k);omega

theorem below88 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F T e a U tag, Ports.Candidate88 F T e a ∧ F.length ≤ G.length ∧
      Conditions false F T U tag ∧
      90 + discount (stage F) F tag ≤ F.length + spill (stage F) F tag ∧
      3 + discount (stage F) F tag ≤ spill (stage F) F tag ∧
      (F.length ≤ 76 → 14 + discount (stage F) F tag ≤ spill (stage F) F tag) ∧
      (lostCount false F tag = 0 →
        90 ≤ F.length + (bridges F tag).length ∧
        ∀ g ∈ bridges F tag, ∃ i j, support (tag g) = [i,j] ∧ rect i j) := by
  obtain ⟨F,T,e,a,c,w⟩ := Ports.below88 h l
  obtain ⟨U,tag,s⟩ := c.2.1
  have b := mixed90 s.pair s.tags
  refine ⟨F,T,e,a,U,tag,c,w,s,b,by omega,by omega,?_⟩
  intro n
  obtain ⟨x,y⟩ := bridgeCount s.pair s.tags n
  exact ⟨by omega,y⟩
#print axioms MC.Cut.below88
end MC.Cut
