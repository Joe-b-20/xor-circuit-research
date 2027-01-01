import FanFrontier
import PieceParity
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}

/-- Tags incident to a wire. -/
def tags (x : Mask) : List Gate → Word → Word
  | g::L, r::R => if x ∈ eqn g then r::tags x L R else tags x L R
  | _,_ => []

def singleOdd (U : Word) (r : Mask) := oddMask r && U.count r == 1

theorem proper (ok : Run t F) (cost : Least F.length) (g) (m : g ∈ F) : (eqn g).Nodup := by
  have fr := freshLeast ok cost
  have n := Bridge.nonzero ok cost g m
  have diff : g.1 ≠ g.2 := by intro h;apply n;unfold val;rw [h];bv_decide
  have p : val g ≠ g.1 ∧ val g ≠ g.2 := by
    have k := ok.1
    clear cost ok diff n
    induction F with
    | nil => contradiction
    | cons f F ih =>
      obtain ⟨⟨u,v⟩,w⟩ := wf_cons.mp k
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨fun h => fr.1 (h.symm ▸ u),fun h => fr.1 (h.symm ▸ v)⟩
      exact ih m fr.2 w
  simp [eqn,Ne.symm p.1,Ne.symm p.2,diff]

theorem atWire (h : Record F d U) (k : ∀ g ∈ F, (eqn g).Nodup) (x : Mask) :
    (tags x F U).length = degreeAt F x ∧ xx (tags x F U) = d x ∧
    ∀ y, (tags x F U).count y ≤ U.count y := by
  induction h with
  | nil => simp [tags,degreeAt,blank];rfl
  | @step G u L g r s ih =>
    obtain ⟨d1,d2,d3⟩ := ih (fun _ m => k _ (List.mem_cons_of_mem _ m))
    have cnt : degreeAt (g::G) x = (eqn g).count x + degreeAt G x := by simp [degreeAt]
    have c := (k g List.mem_cons_self).count (a:=x)
    have sel : bump g r x = if x ∈ eqn g then r else 0 := by
      simp [eqn,List.count_cons,bump,unitV,addV] at c ⊢
      split <;> split <;> split <;> simp_all
    rw [cnt,c,addV,sel,tags]
    by_cases b : x ∈ eqn g
    · rw [if_pos b,if_pos b,if_pos b,List.length_cons]
      refine ⟨by omega,?_,?_⟩
      · change r ^^^ xx (tags x G L) = _
        rw [d2]
      intro y;rw [List.count_cons,List.count_cons];specialize d3 y;split <;> omega
    rw [if_neg b,if_neg b,if_neg b]
    refine ⟨by omega,by simpa using d2,?_⟩
    intro y;rw [List.count_cons];specialize d3 y;split <;> omega

/-- A wire of degree two repeats its tag. At degree three all three
tags cannot be odd, since their sum must be zero. -/
theorem labelCap (z : xx W = 0) (sub : ∀ y, W.count y ≤ U.count y) :
    (W.filter (singleOdd U)).length ≤ 2*(W.length-2) := by
  match W with
  | [] => simp
  | [x] =>
     have hx : x = 0 := by simpa [xx] using z
     subst x;have h : oddMask 0#32 = false := by decide
     simp [singleOdd,h]
  | [x,y] =>
     have hx : x = y := by simp [xx] at z;bv_decide
     subst y
     have k := sub x
     simp at k
     have u : U.count x ≠ 1 := by omega
     simp [singleOdd,u]
  | [x,y,z'] =>
     have h : oddMask (0:Mask) = false := by decide
     rw [←z] at h
     simp only [xx,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,odd_additive _ _] at h
     have v := List.length_filter_le (singleOdd U) [x,y,z']
     apply Nat.le_of_not_gt
     intro n
     simp only [List.length_cons,List.length_nil] at v n
     have m := List.length_filter_eq_length_iff.mp
         (show ([x,y,z'].filter (singleOdd U)).length = [x,y,z'].length by simp only [List.length_cons,List.length_nil];omega)
     simp [singleOdd] at m
     simp_all
  | a::b::c::d::L =>
    have := List.length_filter_le (singleOdd U) (a::b::c::d::L)
    simp only [List.length_cons] at *;omega
end MC.Reverse.Label
