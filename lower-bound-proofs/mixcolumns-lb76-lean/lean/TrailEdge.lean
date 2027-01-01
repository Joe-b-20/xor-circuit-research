import TrailCore
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

def Early (F : List Gate) (c : Point) (a : Spot) :=
  a.2 ∈ front F c a.1 ∧ block a.1 = block c.i ∧ Mark F c.t a
def Ends (F : List Gate) (c : Point) (a : Spot) :=
  ¬∃ b, b.2 ∈ front F c b.1 ∧ Sends F c.t a b
def ends (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (Early F c a ∧ Ends F c a)
def running (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (Early F c a ∧ Lens.live F a.1 a.2)
def earlyLost (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (Early F c a ∧ ¬ Lens.live F a.1 a.2)

theorem Good.tipEarly (q : Good F c) : Early F c (tip c) :=
  ⟨by simp [tip,front],rfl,q.mark⟩

theorem Good.tipEnds (q : Good F c) : Ends F c (tip c) := by
  rintro ⟨⟨j,g⟩,m,_,_,_,ch,pl⟩
  change g ∈ front F c j at m
  change place F (val c.v) j = c.i at pl
  have l := placeLe F (val c.v) j
  have eq : j = c.i := by have := leftOf m;omega
  subst j
  simp [front] at m
  rcases m with rfl|m
  · exact irreflexive q.ok q.mark.1 ch
  have w := q.wf c.i
  simp [front] at w
  have f : Fresh (c.v :: c.earlier) := by
    have z := q.ok.fr
    rw [q.split] at z
    suffices ∀ A B : List Gate, Fresh (A ++ B) → Fresh B from this _ _ z
    intro A B
    induction A with
    | nil => exact id
    | cons k A ih => exact fun t => ih t.2
  apply f.1
  apply allWires (wf_cons.mp w).2 m
  change Child c.v g at ch
  rcases ch with l|l <;> simp [eqn,l]

theorem Good.unique (q : Good F c) (e : Early F c a)
    (m : b.2 ∈ front F c b.1) (s : Sends F c.t a b) (u : Sends F c.t a d) :
    b = d := by
  apply Classical.byContradiction;intro ne
  have z := q.first a e.1 e.2.1 ⟨e.2.2,b,d,s,u,ne⟩
  subst a;exact q.tipEnds ⟨b,m,s⟩

theorem Good.crossing (q : Good F c) (e : Early F c a)
    (m : b.2 ∈ back F c b.1) (s : Sends F c.t a b) : a ∈ ends F c := by
  refine List.mem_filter.mpr ⟨slot e.2.2.1 e.2.2.2.1,decide_eq_true ⟨e,?_⟩⟩
  rintro ⟨d,l,r⟩
  have z := q.unique e l r s
  subst d;exact (q.dom _).2.2 _ m l

theorem Good.previous (q : Good F c) (e : Early F c b) (l : Lens.live F b.1 b.2) :
    ∃ a, Early F c a ∧ Sends F c.t a b := by
  obtain ⟨m,u,d,v⟩ := e.2.2
  obtain ⟨p,r⟩ := q.ok.closed _ m _ (List.mem_filter.mp u).1 (used u)
  have y : ∃ x, (x = b.2.1 ∨ x = b.2.2) ∧ x.getLsbD c.t := by
    unfold val at v
    rw [BitVec.getLsbD_xor] at v
    by_cases a : b.2.1.getLsbD c.t
    · exact ⟨_,.inl rfl,a⟩
    exact ⟨b.2.2,.inr rfl,by simpa [a] using v⟩
  obtain ⟨x,z,k⟩ := y
  have n : x ∉ stage F := by
    intro w
    apply lostEntry q.ok (t:=c.t) _ l
    refine ⟨m,u,d,?_⟩
    rcases z with rfl|rfl
    · exact .inl ⟨w,k⟩
    exact .inr ⟨w,k⟩
  have a : usedAt F b.1 x := by rcases z with rfl|rfl;exact p;exact r
  have c1 : x ∈ wires (front F c b.1) := by
    apply allWires (q.wf _) e.1
    rcases z with rfl|rfl <;> simp [eqn]
  obtain ⟨h,w,rfl,f⟩ := source q.ok (List.mem_filter.mp u).1 a c1 n
  have j : h ∈ front F c (place F (val h) b.1) := by
    by_cases t : place F (val h) b.1 = b.1
    · rw [t];exact w
    have z : place F (val h) b.1 < c.i := by
      have := leftOf e.1;have := placeLe F (val h) b.1;omega
    rw [front,if_pos z];exact (q.dom _).2.1 w
  exact ⟨(_,h),⟨j,(blockPlace _ _ _).trans e.2.1,(q.dom _).2.1 w,f,moved d,k⟩,m,u,d,z,rfl⟩

end
end MC.Cut.Strip.Trail
