import PortalsSources
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}

def Branches (F : List Gate) (r t : Nat) := ∃ a, block a.1 = r ∧ ForkAt F t a
theorem uniqueSink (p : Valid F) (f : ¬Branches F r t)
    (v : Ticket) (n : v ∈ tickets F r t) (z : Ticket) (o : z ∈ tickets F r t)
    (u : Sender) (m : u ∈ emitters F r t)
    (l : Link F t u v) (k : Link F t u z) : v = z := by
  obtain ⟨y,a⟩ := u
  obtain ⟨b,x⟩ := v
  obtain ⟨d,w⟩ := z
  rw [emits] at m
  cases y <;> simp only [Link,Bool.false_eq_true,↓reduceIte,markMem] at m l k
  · have e : b = d := Classical.byContradiction fun h => f ⟨a,m.1,m.2,b,d,l.1,k.1,h⟩
    exact Prod.ext e (l.2.symm.trans k.2)
  have e := l.1.symm.trans k.1
  subst d
  obtain ⟨v1,n1,e1⟩ := ticketMem.mp n
  obtain ⟨_,n2,e2⟩ := ticketMem.mp o
  obtain ⟨s,q,_⟩ := localMem.mp v1
  have g := l.2;have h := k.2
  rcases e1 with rfl|rfl <;> rcases e2 with rfl|rfl
  · rfl
  · have y := congrArg (fun x : Mask => x.getLsbD t) (stageDisjoint p s q g h)
    simp [n1,n2] at y
  · have y := congrArg (fun x : Mask => x.getLsbD t) (stageDisjoint p s q h g)
    simp [n1,n2] at y
  rfl

theorem evenCount (p : Valid F) (f : ¬Branches F r t)  :
    (entries F r t).length = 2 * (collide F r t).length := by
  have d := matchBound (ticketsND p r t) (Y:=emitters F r t) (fun v u => Link F t u v)
    (fromTicket p) (uniqueSink p f)
  rw [countTickets,emitters,List.length_append,List.length_map,List.length_map] at d
  have := lowerCollisions p r t;omega

theorem oneFork (p : Valid F) (v : (entries F r t).length = 1) :
    ∃ c, Good F c ∧ ForkAt F c.t (tip c) ∧ c.t = t ∧ block c.i = r := by
  have k : Branches F r t := Classical.byContradiction fun n => by
    have := evenCount p n;omega
  obtain ⟨a,d,y⟩ := k
  obtain ⟨c,q,l,b,z⟩ := firstFork p (i:=a.1) (g:=a.2) y
  exact ⟨c,q,l,b,z.trans d⟩

end
end MC.Cut.Strip.Portals
