import TrailTickets
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

/-- Every element in X is related to an element of Y, and no element
of Y can be used twice. -/
theorem matchBound {α β : Type} [DecidableEq β] {X : List α} {Y : List β}
    (nd : X.Nodup) (R : α → β → Prop)
    (total : ∀ x ∈ X, ∃ y ∈ Y, R x y)
    (unique : ∀ x ∈ X, ∀ z ∈ X, ∀ y ∈ Y, R x y → R z y → x = z) :
    X.length ≤ Y.length := by
  cases Y with
  | nil =>
    apply Nat.le_of_not_gt;intro w
    obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < X.length from w)
    obtain ⟨_,b,_⟩ := total a m
    contradiction
  | cons b B =>
    have y (x) : ∃ z ∈ b::B, x ∈ X → R x z := by
      by_cases a : x ∈ X
      · obtain ⟨z,t,h⟩ := total x a
        exact ⟨z,t,fun _ => h⟩
      exact ⟨b,List.mem_cons_self,fun m => (a m).elim⟩
    let f := fun x => Classical.choose (y x)
    have z (x) : f x ∈ b::B ∧ (x ∈ X → R x (f x)) := Classical.choose_spec (y x)
    have h : (X.map f).Nodup := injMapND nd (by
      intro x m a u e
      exact unique _ m _ u _ (z x).1 ((z x).2 m) (by rw [e];exact (z a).2 u))
    rw [← List.length_map (f:=f)]
    exact subLen h (by
      intro v k
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp k
      exact (z x).1)

abbrev Sender := Bool × Spot
def Link (F : List Gate) (t : Nat) (u : Sender) (v : Ticket) :=
  if u.1 then u.2 = v.1 ∧ v.2 ∈ stage F
  else Sends F t u.2 v.1 ∧ val u.2.2 = v.2

theorem emits {u : Sender} :
    u ∈ emitters F r t ↔ if u.1 then u.2 ∈ entries F r t else u.2 ∈ markedHere F r t := by
  obtain ⟨y,a⟩ := u
  cases y <;> simp [emitters]

theorem fromTicket (p : Valid F) (v : Ticket) (m : v ∈ tickets F r t) :
    ∃ u ∈ emitters F r t, Link F t u v := by
  obtain ⟨a,x⟩ := v
  obtain ⟨w,z,e⟩ := ticketMem.mp m
  obtain ⟨g,l,k,d⟩ := localMem.mp w
  by_cases n : x ∈ stage F
  · refine ⟨(true,a),emits.mpr (entryMem.mpr ⟨k,g,l,d,?_⟩),show a = a ∧ x ∈ stage F from ⟨rfl,n⟩⟩
    rcases e with rfl|rfl
    · exact .inl ⟨n,z⟩
    exact .inr ⟨n,z⟩
  have s := (List.mem_filter.mp l).1
  obtain ⟨l1,l2⟩ := p.closed _ g _ s (used l)
  obtain ⟨w1,w2⟩ := parents p g
  have y : usedAt F a.1 x ∧ x ∈ wires F := by
    rcases e with rfl|rfl <;> constructor <;> assumption
  obtain ⟨h,b,rfl,u⟩ := source p s y.1 y.2 n
  have f : Mark F t (place F (val h) a.1,h) := ⟨b,u,moved d,z⟩
  have j : Sends F t (place F (val h) a.1,h) a := ⟨g,l,d,e,rfl⟩
  exact ⟨(false,(_,h)),emits.mpr (markMem.mpr ⟨(inRegion j).symm.trans k,f⟩),
    by simp only [Link,Bool.false_eq_true,↓reduceIte];exact ⟨j,True.intro⟩⟩

theorem toTicket (p : Valid F) (u : Sender) (m : u ∈ emitters F r t) :
    ∃ v ∈ tickets F r t, Link F t u v := by
  obtain ⟨y,a⟩ := u
  have l := emits.mp m
  cases y
  · obtain ⟨k,s⟩ := markMem.mp l
    obtain ⟨b,v⟩ := successor p s
    have z : b ∈ within F r t := localMem.mpr ⟨v.1,v.2.1,(inRegion v).trans k,v.2.2.1⟩
    exact ⟨(b,val a.2),ticketMem.mpr ⟨z,s.2.2.2,v.2.2.2.1⟩,
      by simp [Link,v]⟩
  obtain ⟨k,s,u,d,v⟩ := entryMem.mp l
  have w : a ∈ within F r t := localMem.mpr ⟨s,u,k,d⟩
  rcases v with ⟨c,z⟩|⟨c,z⟩
  · exact ⟨(a,a.2.1),ticketMem.mpr ⟨w,z,.inl rfl⟩,by simp [Link,c]⟩
  exact ⟨(a,a.2.2),ticketMem.mpr ⟨w,z,.inr rfl⟩,by simp [Link,c]⟩

end
end MC.Cut.Strip.Trail
