import SupplyClean
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000
variable {G : List Gate} {I : Word} {x u v w z : Mask} {a b c d : Nib}

def allowed (x : Mask) := clearAt x ∨ nib 3 x = 0
def off (a : Nib) (x : Mask) : Mask := if a = 0 then 0 else x
def lab (a : Nib) : Mask := (a.zeroExtend 32) <<< 4
def eight (a b c d : Nib) (u v w z : Mask) : Board :=
  [(row 3,1),(row 11,2),(row 19,4),(row 27,8),
   (off a u,lab a),(off b v,lab b),(off c w,lab c),(off d z,lab d)]

theorem useful (l : lines a b c d u v w z)
    (hu : allowed u) (hv : allowed v) (hw : allowed w) (hz : allowed z) :
    clearAt (off a u) ∧ clearAt (off b v) ∧ clearAt (off c w) ∧ clearAt (off d z) := by
  simp only [allowed,lines,xor4,clearAt,off,nib,even] at *
  bv_decide (config := {timeout := 120})

theorem matchEight (l : lines a b c d u v w z) :
    pattern (eight a b c d u v w z) := by
  have eq : (row 3,row 11,row 19,row 27) =
    (0x08088c84#32,0x088c8408#32,0x8c840808#32,0x8408088c#32) := by decide
  obtain ⟨r,s,t,m⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj |>.imp_right (And.imp_right Prod.mk.inj)
  simp only [pattern,eight,pull,List.foldr_cons,List.foldr_nil,r,s,t,m,down,lines,xor4,off,lab,V] at *
  bv_decide (config := {timeout := 120})

theorem runEven (w : containsAll I G) (s : ∀ x ∈ I, clearAt x) :
    ∀ x ∈ G.map val ++ I, clearAt x := by
  induction G with
  | nil => exact s
  | cons g G ih =>
    have p := ih w.2.2
    intro x m
    rcases List.mem_cons.mp m with rfl|e
    · have h := p _ w.1;have k := p _ w.2.1
      simp only [clearAt,val,nibXor,even] at h k ⊢;bv_decide
    exact p _ e

theorem allowedSource (p : basic I) (m : x ∈ I) : allowed x := by
  by_cases q : nib 3 x = 0
  · exact .inr q
  have f := p.1 x m 3 (by decide) q
  left
  simp only [clearAt,localTo,stripe,nib,even] at f ⊢;bv_decide
end MC.Cut.Strip.Supply
