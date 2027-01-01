import Requests
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 4000000
variable {gs : List Gate} {x y z h i e : Mask} {L : Word}

def Edge (L : Word) (x y : Mask) := Near (x ^^^ y) 2 → debt x y ∈ sums L

theorem Edge.turn (p : Edge L x y) : Edge L y x := by
  unfold Edge;rw [debtSym y x,BitVec.xor_comm y x];exact p

theorem edge3 (x y z : Mask) : ∃ L : Word, L.length = 2 ∧ Edge L x y ∧ Edge L y z ∧ Edge L x z := by
  by_cases a : Near (x ^^^ y) 2
  · by_cases c : Near (y ^^^ z) 2
    · refine ⟨[debt x y,debt y z],rfl,fun _ => memberSum (by simp),fun _ => memberSum (by simp),?_⟩
      intro r
      rw [← debtTriangle a c r]
      exact add (memberSum (by simp)) (memberSum (by simp))
    exact ⟨[debt x y,debt x z],rfl,fun _ => memberSum (by simp),fun p => (c p).elim,
      fun _ => memberSum (by simp)⟩
  exact ⟨[debt y z,debt x z],rfl,fun p => (a p).elim,fun _ => memberSum (by simp),
    fun _ => memberSum (by simp)⟩

theorem diff (p : At gs e h) (q : At gs e i) (k : h ≠ i → Edge L h i) :
    asks e h ^^^ asks e i ∈ sums L := by
  by_cases v : h = i
  · rw [v,BitVec.xor_self];exact zero _
  rw [(requestPair p q).2]
  exact k v (requestPair p q).1

theorem cover2 {H : Word} (m : H.length ≤ 2) : ∃ x y : Mask, H ⊆ [x,y] := by
  match H with
  | [] => exact ⟨0,0,by simp⟩
  | [x] => exact ⟨x,0,by simp⟩
  | [x,y] => exact ⟨x,y,List.Subset.refl _⟩
  | _::_::_::_ => simp at m

theorem cover3 {H : Word} (m : H.length ≤ 3) : ∃ x y z : Mask, H ⊆ [x,y,z] := by
  cases H with
  | nil => exact ⟨0,0,0,by simp⟩
  | cons x H =>
    obtain ⟨y,z,u⟩ := cover2 (H:=H) (by simpa using m)
    exact ⟨x,y,z,List.cons_subset.mpr ⟨by simp,fun _ j => List.mem_cons_of_mem _ (u j)⟩⟩

/-- Unless the paid equations suffice on their own, shadow helpers must
outnumber the outstanding rank by at least one. -/
theorem shadowBound (ok : Run true gs) (w : b gs ≤ 2) :
    4 ≤ b gs + ((shadow gs).length : Int) := by
  have bp := Dense.paidCost true gs
  change _ ≤ b gs at bp
  have n : 2 ≤ (shadow gs).length := by
    apply Classical.byContradiction; intro l
    have t := funding (L:=[]) ok (by
      intro e _ h p i q
      apply diff p q
      intro a
      have := subLen (xs:=[h,i]) (ys:=shadow gs) (by simp [a])
        (by simp [p.1,q.1])
      simp only [List.length_cons,List.length_nil] at this
      omega)
    simp only [List.length_nil] at t;omega
  by_cases v : (shadow gs).length ≤ 2
  · obtain ⟨x,y,s⟩ := cover2 v
    have k : Edge [debt x y] x y := fun _ => memberSum (by simp)
    have t := funding (L:=[debt x y]) ok (by
      intro e _ h p i q
      apply diff p q
      have u := s p.1
      have r := s q.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at u r
      rcases u with rfl|rfl <;> rcases r with rfl|rfl <;> first | exact fun _ => k | exact fun _ => k.turn | simp)
    simp only [List.length_cons,List.length_nil] at t;omega
  by_cases v' : (shadow gs).length ≤ 3
  · obtain ⟨x,y,z,s⟩ := cover3 v'
    obtain ⟨K,m,k,l,r⟩ := edge3 x y z
    have t := funding (L:=K) ok (by
      intro e _ h p i q
      apply diff p q
      have u := s p.1
      have a := s q.1
      simp only [List.mem_cons,List.not_mem_nil,or_false] at u a
      rcases u with rfl|rfl|rfl <;> rcases a with rfl|rfl|rfl <;>
        first | exact fun _ => k | exact fun _ => k.turn | exact fun _ => l | exact fun _ => l.turn
              | exact fun _ => r | exact fun _ => r.turn | simp)
    omega
  omega

def Triple (gs : List Gate) (e : Mask) :=
  ∃ h i j, At gs e h ∧ At gs e i ∧ At gs e j ∧
    asks e h ≠ asks e i ∧ asks e h ≠ asks e j ∧ asks e i ≠ asks e j

theorem noTriple (n : ¬ Triple gs e) : ∃ v, Fits gs e [v] := by
  by_cases w : ∃ h i, At gs e h ∧ At gs e i ∧ asks e h ≠ asks e i
  · obtain ⟨h,i,p,q,d⟩ := w
    have f (j) (s : At gs e j) : asks e j = asks e h ∨ asks e j = asks e i := by
      by_cases u : asks e j = asks e h
      · exact .inl u
      exact .inr (by apply Classical.byContradiction; intro t;exact n ⟨h,i,j,p,q,s,d,Ne.symm u,Ne.symm t⟩)
    refine ⟨asks e h ^^^ asks e i,?_⟩
    intro j a k c
    rcases f j a with r|r <;> rcases f k c with t|t <;> rw [r,t]
    · rw [BitVec.xor_self];exact zero _
    · exact memberSum (by simp)
    · rw [BitVec.xor_comm];exact memberSum (by simp)
    rw [BitVec.xor_self];exact zero _
  refine ⟨0,?_⟩
  intro h p i q
  have a : asks e h = asks e i := by apply Classical.byContradiction; intro k;exact w ⟨h,i,p,q,k⟩
  rw [a,BitVec.xor_self];exact zero _

theorem listFunding (D : Word) (n : ∀ e ∈ D, ¬ Triple gs e) :
    ∃ K : Word, K.length = D.length ∧ ∀ e ∈ D, Fits gs e K := by
  induction D with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x D ih =>
    obtain ⟨v,p⟩ := noTriple (n x List.mem_cons_self)
    obtain ⟨K,m,s⟩ := ih (fun y j => n y (List.mem_cons_of_mem _ j))
    refine ⟨[v] ++ K,by simp [m],?_⟩
    intro e t h a i c
    rcases List.mem_cons.mp t with rfl|j
    · exact Dense.appL _ _ (p h a i c)
    exact Dense.appR _ _ (s _ j h a i c)

theorem tripleNeeded (ok : Run true gs) (k : b gs + ((far gs).length : Int) < 3) :
    ∃ e ∈ far gs, Triple gs e := by
  apply Classical.byContradiction; intro h
  obtain ⟨K,m,s⟩ := listFunding (far gs) (gs:=gs) (fun e i t => h ⟨e,i,t⟩)
  have := funding ok s
  omega
end
#print axioms MC.Bridge.shadowBound
#print axioms MC.Bridge.tripleNeeded
end MC.Bridge
