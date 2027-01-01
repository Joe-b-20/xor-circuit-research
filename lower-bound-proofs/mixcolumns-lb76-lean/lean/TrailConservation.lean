import TrailMatch
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem oneSource (p : Valid F) (u : Sender) (m : u ∈ emitters F r t)
    (z : Sender) (n : z ∈ emitters F r t) (v : Ticket)
    (a : Link F t u v) (b : Link F t z v) : u = z := by
  obtain ⟨y,⟨i,g⟩⟩ := u
  obtain ⟨w,⟨j,h⟩⟩ := z
  rw [emits] at m n
  cases y <;> cases w <;> simp only [Link,Bool.false_eq_true,↓reduceIte,markMem] at m n a b
  · have e := sameGate p.fr n.2.1 m.2.1 (a.2.trans b.2.symm)
    change g = h at e
    subst h
    have k : i = j := a.1.2.2.2.2.symm.trans b.1.2.2.2.2
    subst j;rfl
  · exact (nonstage m.2.2.1 (a.2.symm ▸ b.2)).elim
  · exact (nonstage n.2.2.1 (b.2.symm ▸ a.2)).elim
  exact congrArg (Prod.mk true) (a.1.trans b.1.symm)

theorem oneSink (p : Valid F) (f : ¬Forked F r)
    (v : Ticket) (n : v ∈ tickets F r t) (z : Ticket) (o : z ∈ tickets F r t)
    (u : Sender) (m : u ∈ emitters F r t)
    (l : Link F t u v) (k : Link F t u z) : v = z := by
  obtain ⟨y,a⟩ := u
  obtain ⟨b,x⟩ := v
  obtain ⟨d,w⟩ := z
  rw [emits] at m
  cases y <;> simp only [Link,Bool.false_eq_true,↓reduceIte,markMem] at m l k
  · have e : b = d := Classical.byContradiction fun h => f ⟨t,a,m.1,m.2,b,d,l.1,k.1,h⟩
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

theorem lowerCollisions (p : Valid F) (r t : Nat) :
    (entries F r t).length ≤ 2 * (collide F r t).length := by
  have d := matchBound (emittersND p r t) (Y:=tickets F r t) (Link F t) (toTicket p)
    (fun u m z n v _ => oneSource p u m z n v)
  rw [countTickets,emitters,List.length_append,List.length_map,List.length_map] at d
  omega

theorem conservation (p : Valid F) (f : ¬Forked F r) (t : Nat) :
    (entries F r t).length = 2 * (collide F r t).length := by
  have d := matchBound (ticketsND p r t) (Y:=emitters F r t) (fun v u => Link F t u v)
    (fromTicket p) (oneSink p f)
  rw [countTickets,emitters,List.length_append,List.length_map,List.length_map] at d
  have := lowerCollisions p r t;omega
#print axioms conservation

end
end MC.Cut.Strip.Trail
