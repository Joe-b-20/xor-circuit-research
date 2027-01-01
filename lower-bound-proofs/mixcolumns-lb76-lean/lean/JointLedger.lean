import JointWork
import JointCount
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
noncomputable section
variable {G : List Gate} {B : List (Nib × Mask)}

def funds (F : List Gate) := (F.filter allExt).length + (F.filter aux2).length + (F.filter rowFee).length

theorem feeMore (g : Gate) (F : List Gate) :
    funds F + (if allExt g then 1 else 0) ≤ funds (g::F) ∧
    (rowFee g ∨ aux2 g → funds F + 1 ≤ funds (g::F)) := by
  unfold funds
  rw [List.filter_cons,List.filter_cons,List.filter_cons]
  cases allExt g <;> cases aux2 g <;> cases rowFee g <;> simp <;> omega

theorem exitNil (n : ¬rowFee g ∨ quiet g.1) : exits2 (g::F) = exits2 F := by
  unfold exits2;rw [List.filter_cons,if_neg]
  intro v
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp v
  rcases n with n|n
  · exact n a
  simp [n] at b

theorem stepLedger (p : Valid G) (z : stable G)
    (sub : F.Sublist G) (wf : wellFormed F) (fr : Fresh F) (a : Work G F T B U) :
    20 + 2*(exits2 F).length ≤ U.length + T.length +
      (B.length + 2*(exits2 F).length - 3) + funds F ∧
    23 + 2*(exits2 F).length + (G.filter allExt).length ≤ U.length + T.length +
      (B.length + 2*(exits2 F).length - 3) + funds F + (G.filter Seventh.incoming).length := by
  induction F generalizing T B U with
  | nil =>
    have y : ∀ t ∈ T, t.2 ∈ inputs ∨ t.2 &&& in12 = 0 := by
      intro t m
      simpa only [wires,List.map_nil,List.nil_append] using (a.ready _ m).2
    have e := endForest (F:=G) (W:=B) (T:=T) a.supp a.bal z a.align a.q y
    have r := fourCold p y (spanEnd a.span)
    have s := sevenCold p y (spanEnd7 a.spanSeven)
    rw [show (exits2 []).length = 0 by rfl];omega
  | cons g F ih =>
    have sub' : F.Sublist G := ((List.Sublist.refl F).cons g).trans sub
    have f := (wf_cons.mp wf).2
    have r : Fresh F := fr.2
    obtain ⟨b,b'⟩ := feeMore g F
    by_cases j : Seventh.incoming g
    · have off : ¬rowFee g := fun h => by
        have q := (rowHot h).1
        simp [Seventh.incoming,q] at j
      obtain ⟨V,w,l⟩ := takeEntry sub' wf (sub.subset List.mem_cons_self) j a
      obtain ⟨a1,a2⟩ := ih sub' f r w
      rw [exitNil (.inl off)]
      constructor <;> omega
    by_cases use : val g ∈ T.map Prod.snd ∧ quiet (val g) ∧ val g &&& in12 ≠ 0
    · obtain ⟨m,q,n⟩ := use
      have d := b' (feeHit q n)
      have k : key g.1 = key g.2 := by
        rw [keyZero,val,keyAdd] at q;bv_decide
      by_cases x : quiet g.1
      · have y : quiet g.2 := (keyZero _).mpr (k ▸ (keyZero _).mp x)
        obtain ⟨V,w,l⟩ := takePull wf fr j m x y a
        obtain ⟨a1,a2⟩ := ih sub' f r w
        rw [exitNil (.inr x)]
        constructor <;> omega
      have y : ¬quiet g.2 := fun v => x ((keyZero _).mpr (k.trans ((keyZero _).mp v)))
      obtain ⟨V,w,l⟩ := takeLift sub' wf fr j m x y k a
      obtain ⟨a1,a2⟩ := ih sub' f r w
      rw [show (liftW g T B).length = B.length + 2 by rfl] at a1 a2
      have casesE : (exits2 (g::F)).length = (exits2 F).length ∨
          (exits2 (g::F)).length = (exits2 F).length + 1 := by
        unfold exits2;rw [List.filter_cons];split <;> simp
      rcases casesE with v|v <;> constructor <;> omega
    have off : ¬rowFee g := by
      intro h
      exact use ⟨a.pend _ (List.contains_iff_mem.mp h) List.mem_cons_self,rowHot h⟩
    have v : val g ∉ T.map Prod.snd ∨ ¬quiet (val g) ∨ val g &&& in12 = 0 := by
      by_cases o : val g ∈ T.map Prod.snd
      · right;by_cases t : quiet (val g)
        · exact .inr (Classical.byContradiction fun e => use ⟨o,t,e⟩)
        exact .inl t
      exact .inl o
    obtain ⟨a1,a2⟩ := ih sub' f r (takeSkip j v a)
    rw [exitNil (.inl off)]
    constructor <;> omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
