import TenHigh
import HighPair
import HighTrace
import RoomHigh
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
open Physical
noncomputable section

/-- All correct fresh computations with ten distinct inactive keys. -/
theorem inactivePrice (p : Valid F) (A : Word) (len : 10 ≤ A.length) (nd : A.Nodup)
    (sub : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬Triple.act y) :
    33 + over F ≤ (F.filter charged).length := by
  by_cases h : evenActive F
  · exact overEven p h
  have := roomIfOdd p h A nd sub na
  omega

theorem cleanSevenPrice (p : Valid F) (cl : Clean F [7]) :
    33 + over F ≤ (F.filter charged).length ∧
    47 + over F ≤ visible F ∧ 50 ≤ visible F + (F.filter aux2).length := by
  obtain ⟨a,ma,b,mb,i,j,x,y,u,v,w⟩ := highPair (F:=F) (highTrace p cl)
  obtain ⟨A,len,t,s,d⟩ := tenHigh p ma mb i j x y u v w
  have n := inactivePrice p A (by omega) t s d
  have := (table p.ok).1
  have := visiblePartition F
  refine ⟨n,by omega,?_⟩
  by_cases low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16
  · have := (focused35 p low).1
    have := (exactJoint p.ok low).1
    omega
  omega

def remaining76 (F : List Gate) :=
  profile7 F = [1,1,15,12,1,34,49] ∨
  profile7 F = [1,1,16,13,0,34,50] ∨
  (profile7 F = [2,2,15,12,0,35,50] ∧ doublePosition F)

structure CleanEndpoint (F : List Gate) : Prop extends FourBoundary F where
  uniform : evenActive F
  exactInputs : over F + (F.filter incoming).length + (F.filter aux2).length = 17
  exactInterior : (F.filter charged).length = 33 + over F
  cases : remaining76 F

/-- Counting the inactive keys required on route 7 rules out the fourth
profile. The other three are necessary, with no construction assumed. -/
theorem threeProfiles (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    CleanEndpoint F := by
  have seven : Clean F [7] := fun i m => cl i ((by decide : [7] ⊆ [5,6,7]) m)
  have b := fourBoundary p l cl
  have := (cleanSevenPrice p seven).1
  have := visiblePartition F
  have := b.exactTotal
  have := b.top
  obtain ⟨par,remaining⟩|⟨_,q,_⟩ := b.alternatives
  · exact ⟨b,par,by omega,by omega,remaining⟩
  simp only [profile7,List.cons.injEq] at q
  omega

end
end MC.Cut.Strip.Fold.Triad.Exterior
