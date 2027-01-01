import TagPoint
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}
/-- Each selected gate is counted at least once by any wire cover. -/
theorem cover (D : Test) (h : Record F d U) (s : ∀ g ∈ F, ∃ x ∈ W, x ∈ eqn g) :
    (U.filter D).length ≤ (W.map fun x => ((tags x F U).filter D).length).sum := by
  induction h with
  | nil => simp
  | @step G u L g r recd ih =>
    specialize ih (fun _ m => s _ (List.mem_cons_of_mem _ m))
    obtain ⟨x,m,k⟩ := s g List.mem_cons_self
    have inc (A : Word) :
        (A.map fun x => ((tags x (g::G) (r::L)).filter D).length).sum =
        (A.map fun x => ((tags x G L).filter D).length).sum +
        (A.filter fun x => decide (x ∈ eqn g) && D r).length := by
      induction A with
      | nil => simp
      | cons y A aux =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,aux,tags]
        by_cases b : y ∈ eqn g <;> cases dr : D r <;>
          simp [b,dr] <;> omega
    rw [inc W,List.filter_cons]
    split
    next dr =>
      have a : x ∈ W.filter (fun y => decide (y ∈ eqn g) && D r) := by simp [m,k,dr]
      have := List.length_pos_of_mem a
      rw [List.length_cons];omega
    omega

def ev (x : Mask) := !oddMask x

theorem evenCover (ok : Run t F) (g) (m : g ∈ F) :
    ∃ x ∈ (wires F).filter ev, x ∈ eqn g := by
  suffices h : ∃ x ∈ eqn g, oddMask x = false by
    obtain ⟨x,i,o⟩ := h
    exact ⟨x,List.mem_filter.mpr ⟨allWires ok.1 m i,by simp [ev,o]⟩,i⟩
  by_cases b : oddMask g.1 = true
  · by_cases c : oddMask g.2 = true
    · exact ⟨val g,by simp [eqn],by simp [val,odd_additive _ _,b,c]⟩
    exact ⟨g.2,by simp [eqn],by simpa using c⟩
  exact ⟨g.1,by simp [eqn],by simpa using b⟩

theorem evenCap (p : Duality t F T U) (cost : Least F.length) :
    (U.filter (singleOdd U)).length ≤ 2*mass t F ev := by
  refine Nat.le_trans (cover _ p.recd (evenCover p.ok)) ?_
  unfold mass
  generalize hw : (wires F).filter ev = W
  have sub : ∀ x ∈ W, oddMask x = false := by
    subst W; intro x m; simpa [ev] using (List.mem_filter.mp m).2
  clear hw
  induction W with
  | nil => simp
  | cons x W ih =>
    specialize ih (fun _ m => sub _ (List.mem_cons_of_mem _ m))
    have out : x ∉ core t := fun k => by
      have a := sub x List.mem_cons_self
      rw [boundary_odd t _ k] at a; contradiction
    obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok cost) x
    rw [away out] at z
    have cap := labelCap z u
    rw [l] at cap
    simp only [List.map_cons,List.sum_cons,weight,if_neg out] at *
    omega

end MC.Reverse.Label
