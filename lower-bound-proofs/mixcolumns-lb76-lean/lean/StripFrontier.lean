import StripTrace
import StripMinimum
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2900000
set_option maxRecDepth 7800
variable {F G T : List Gate} {U : Word} {tag : Gate → Mask}

/-- Distinct gate-position pairs. No claim of distinct canceled wires. -/
def Paths (F : List Gate) (tag : Gate → Mask) (K : List (Gate × Nat)) : Prop :=
  K.Nodup ∧ ∀ k ∈ K, k.1 ∈ F ∧ Affected F tag k.1 k.2

theorem traceBound (p : Forward F U) (eq : U = F.map tag) :
    ∃ K, Paths F tag K ∧ 83 + unused F + unusedGates F tag ≤ F.length + K.length := by
  obtain ⟨K,d,h,l⟩ := certificates p eq
  have w := loadFloor p eq
  exact ⟨K,⟨d,h⟩,by omega⟩

theorem everyMinimumTraced (m : Minimum F) :
    ∃ tag K, Detail F tag ∧ Paths F tag K ∧
      83 + unused F + unusedGates F tag ≤ F.length + K.length := by
  obtain ⟨_,_,tag,p,_,eq,r⟩ := matchAll m
  obtain ⟨K,a,b⟩ := traceBound (direct p) eq
  exact ⟨tag,K,details p eq r,a,b⟩

theorem seven (h : Computes G) (n : G.length ≤ 76) :
    ∃ F T e a U tag K, Ports.Remaining76 F T e a ∧ F.length = 76 ∧
      Conditions false F T U tag ∧ 0 < lostCount false F tag ∧
      14 + discount (stage F) F tag ≤ spill (stage F) F tag ∧
      7 + unused F + credit F tag ≤ spill (stage F) F tag ∧
      Paths F tag K ∧ 7 + unused F + unusedGates F tag ≤ K.length := by
  obtain ⟨F,T,e,a,p⟩ := Ports.frontier76 h n
  have l : F.length = 76 := p.1.1.1.1.1.1.2.1
  obtain ⟨U,tag,c⟩ := p.2.1
  obtain ⟨K,v,w⟩ := traceBound (direct c.pair) c.tags
  have b := details c.pair c.tags c.reads
  have m := b.2.1
  obtain ⟨x,y⟩ := b.2.2.2.2.2 (by omega)
  exact ⟨F,T,e,a,U,tag,K,p,l,c,x,by omega,y,v,by omega⟩

def surplus (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  feeAt (stage F) j + volume F tag j + 4 - billAt j

theorem witnessProfile :
    Computes witness ∧ witness.length = 88 ∧ Reads false witness Example.tag ∧
    lostCount false witness Example.tag = 0 ∧ spill (stage witness) witness Example.tag = 7 ∧
    positions.map (avoided witness Example.tag) = [0,4,0,0,3,0,0,0] ∧
    positions.map (volume witness Example.tag) = [8,8,7,11,8,7,6,7] ∧
    positions.map (surplus witness Example.tag) = [1,1,0,1,2,0,0,0] ∧
    unused witness = 0 ∧ unusedGates witness Example.tag = 0 ∧
    duplicates witness Example.tag = 0 :=
  ⟨correct88,size88,Example.verified,by native_decide⟩
#print axioms MC.Cut.Strip.traceBound
#print axioms MC.Cut.Strip.everyMinimumTraced
#print axioms MC.Cut.Strip.seven
#print axioms MC.Cut.Strip.witnessProfile
end MC.Cut.Strip
