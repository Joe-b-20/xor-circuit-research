import NoSaturation
import InnerClose
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

theorem Inner.contradiction (S : Inner F r M a) (p : Timely F) (w : Window (singleBlock r) M) : False := by
  obtain ⟨b,mb,c,mc,nd,ab,bc⟩ := S.sequence p w
  have n := (mx S.root).2.2.2
  obtain ⟨i,v,o⟩ := bitOff (M:=M) n (by unfold ext;bv_decide)
  have reserve := exteriorFree p.toLeast w S.root S.same
  apply noLocalShiftSingle p.toLeast w (S.closed p w) (List.length_pos_of_mem S.root)
    (shearAt i (val b)) (shearAdd _ _) (fun _ t => shearFixed o t _)
  intro x h bad
  have eq := (uniformPorts p.toLeast w n reserve S.same h).resolve_left (fun j => bad (by bv_decide))
  have bit : x.getLsbD i := by
    have hx : (x &&& ~~~M).getLsbD i := eq.symm ▸ v
    simp [o] at hx;exact hx.1
  rw [shearAt,if_pos bit]
  have nz : x &&& M ≠ 0 := fun t => S.noPort ((show x = ext M a by bv_decide) ▸ h)
  have y : x ∉ 0 :: stage F := fun j => bad ((stageProject p.valid w j).resolve_left nz)
  obtain ⟨g,t,rfl,q⟩ := sharedSource p.toLeast (singleBlock r) x h.1 h.2 y
  have edge {u v : Gate} (mu : u ∈ carriers F (singleBlock r) M)
      (mv : v ∈ carriers F (singleBlock r) M) (i : Child u v) :
      val u ^^^ val v ∈ free F (singleBlock r) ∧
        reaches F (singleBlock r) (val u ^^^ val v) ∧
        (val u ^^^ val v) &&& M = val u ^^^ val v := by
    have k := follow (mx mv).1 (acrossIff.mp (mx mv).2.1).2.1
    have d : EitherGate v (val u) (val v ^^^ val u) := childPair i
    have e := (S.same _ mu).trans (S.same _ mv).symm
    refine ⟨freePair p.valid mv (.inl i),?_,by unfold ext at e;bv_decide⟩
    rw [BitVec.xor_comm]
    exact d.swap.left.elim (fun h => h.symm ▸ k.1) (fun h => h.symm ▸ k.2)
  rcases capThree S.cap S.root mb mc nd (mix t q nz bad) with d|d|d <;> subst g
  · exact .inr (edge S.root mb ab)
  · exact .inl (by simp)
  rw [BitVec.xor_comm]
  exact .inr (edge mb mc bc)

/-- A smaller cut contained entirely in the exclusive part of a larger
    cut must have four mixed gates if the larger cut erases at most one. -/
theorem nestedFour (p : Timely F) (w : Window B M) (b : B r)
    (e : (erased F B M).length ≤ 1)
    (sub : carriers F (singleBlock r) M ⊆ remnant F B)
    (d : reaches F (singleBlock r) x) (z : x &&& M ≠ x) :
    4 ≤ (carriers F (singleBlock r) M).length := by
  have v := singleWindow w b
  obtain ⟨y,s,l,h⟩ := findForeign p.valid v d z
  have red := Trim.toReduced p
  have i := threeMixed p.toLeast ⟨red.noTriangle,red.noUndo⟩ v s l h
  apply Nat.le_of_not_gt;intro no
  obtain ⟨a,u⟩ := innerOfThree p v b e sub (by omega)
  exact u.contradiction p v

theorem Star.nestedFour (S : Star F B M a) (p : Timely F) (w : Window B M)
    (e : (erased F B M).length ≤ 1) :
    ∃ r ∈ blocks, B r ∧ 4 ≤ (carriers F (singleBlock r) M).length ∧
      carriers F (singleBlock r) M ⊆ remnant F B ∧
      (carriers F B M).length + (carriers F (singleBlock r) M).length ≤ Routes.repeats F ∧
      (carriers F (singleBlock r) M).length ≤ forced F B := by
  obtain ⟨r,t,b,l,s,n,h⟩ := S.overlap p w
  obtain ⟨g,k⟩ := List.exists_mem_of_length_pos (show 0 < (carriers F (singleBlock r) M).length by omega)
  have v := (mx k).2.2.2
  have d := (acrossIff.mp (mx k).2.1).2.1
  exact ⟨r,t,b,Spill.nestedFour p w b e s d (fun j => v (by unfold ext;bv_decide)),s,n,h⟩

theorem Star.seven (S : Star F B M a) (p : Timely F) (w : Window B M) :
    7 ≤ Routes.repeats F := by
  obtain ⟨r,t,b,l,s,n,h⟩ := S.overlap p w
  by_cases m : 4 ≤ (carriers F B M).length
  · omega
  obtain ⟨u,y,_⟩ := acrossIff.mp (mx S.root).2.1
  have k := (mx S.root).2.2.2
  have j : val a &&& M ≠ val a := fun z => k (by unfold ext;bv_decide)
  have red := Trim.toReduced p
  have q := threeMixed p.toLeast ⟨red.noTriangle,red.noUndo⟩ w y u j
  have v := displace p.toLeast w y u j
  have d := alteredTwo red w (by omega)
  obtain ⟨_,_,_,f,_,z,_⟩ := S.nestedFour p w (by omega)
  omega
#print axioms nestedFour
#print axioms Star.seven
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
