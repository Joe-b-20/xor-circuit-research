import EchoResult
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

abbrev TestBit := Mask → Bool
structure Linear (f : TestBit) : Prop where
  zero : f 0 = false
  add : ∀ x y, f (x ^^^ y) = (f x ^^ f y)

def residue (F : List Gate) (i : Nat) (x : Mask) :=
  if x ∈ stage F then (0 : Mask) else rest i x

def label (F : List Gate) (f : TestBit) (i : Nat) (x : Mask) :=
  f (residue F i x)

def arrivals (F : List Gate) (r : Nat) :=
  (Lens.slots F).filter fun a => block a.1 == r && incoming F a.1 a.2 != 0

theorem arrival {a : Spot} : a ∈ arrivals F r ↔ a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧
    block a.1 = r ∧ incoming F a.1 a.2 ≠ 0 := by
  rw [arrivals,List.mem_filter,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
  refine ⟨fun m => ?_,fun m => ⟨slot m.1 m.2.1,m.2.2⟩⟩
  have z := m.1
  obtain ⟨i,s,k⟩ := List.mem_flatMap.mp z
  obtain ⟨g,w,v⟩ := List.mem_map.mp k
  obtain rfl := v
  exact ⟨(List.mem_filter.mp w).1,List.mem_filter.mpr ⟨s,(List.mem_filter.mp w).2⟩,m.2⟩

theorem split (F : List Gate) (i : Nat) (x : Mask) :
    rest i x = residue F i x ^^^ rawIn F i x := by
  by_cases u : x ∈ stage F <;> simp [residue,rawIn,u]

theorem rule (l : Linear f) (u : i ∈ usesAt F g) :
    label F f i (val g) =
    ((label F f i g.1 ^^ label F f i g.2) ^^ f (incoming F i g)) := by
  have e : residue F i (val g) = (residue F i g.1 ^^^ residue F i g.2) ^^^ incoming F i g := by
    rw [show residue F i (val g) = rest i (val g) from if_neg (Lens.nonstage u),
      val,restXor,split F i g.1,split F i g.2,Flow.incoming]
    bv_decide
  unfold label;rw [e,l.add,l.add]

theorem movedLabel (F : List Gate) (f : TestBit) (i : Nat) (x : Mask) :
    label F f (place F x i) x = label F f i x := by
  by_cases n : x ∈ stage F
  · simp [label,residue,n]
  simp only [label,residue,if_neg n,Flow.rest,placedView x n]

theorem findInput (p : Valid F) (l : Linear f) (w : wellFormed G) (a : G ⊆ F)
    (s : i ∈ positions) (m : x ∈ wires G) (u : usedAt F i x) (v : label F f i x) :
    ∃ j g, g ∈ G ∧ j ∈ usesAt F g ∧ block j = block i ∧ j ≤ i ∧ f (incoming F j g) := by
  induction G generalizing i x with
  | nil =>
    have n := (stageInfo p.fr).1 m
    simp only [label,residue,if_pos n,l.zero,Bool.false_eq_true] at v
  | cons g G ih =>
    obtain ⟨⟨a1,a2⟩,w1⟩ := wf_cons.mp w
    obtain ⟨mg,b⟩ := List.cons_subset.mp a
    have ret (j h) (d : h ∈ G) (v : j ∈ usesAt F h) (eq : block j = block i)
        (k : j ≤ i) (y : f (incoming F j h)) :
        ∃ j h, h ∈ g::G ∧ j ∈ usesAt F h ∧ block j = block i ∧ j ≤ i ∧ f (incoming F j h) :=
      ⟨_,_,List.mem_cons_of_mem _ d,v,eq,k,y⟩
    rcases List.mem_cons.mp m with rfl|m
    · have n : val g ∉ stage F := by intro h;simp only [label,residue,if_pos h,l.zero,Bool.false_eq_true] at v
      let k := place F (val g) i
      have c : k ∈ usesAt F g := charged s u n
      have d : block k = block i := blockPlace _ _ _
      have h : k ≤ i := by unfold k place;split <;> omega
      have e : label F f k (val g) := (movedLabel _ _ _ _).trans v
      rw [rule l c] at e
      by_cases y : f (incoming F k g)
      · exact ⟨_,_,List.mem_cons_self,c,d,h,y⟩
      have k1 := (List.mem_filter.mp c).1
      obtain ⟨r1,r2⟩ := p.closed g mg k k1 (used c)
      have o : label F f k g.1 ∨ label F f k g.2 := by
        by_cases t : label F f k g.1
        · exact .inl t
        simp [y,t] at e;exact .inr e
      rcases o with t|t
      · obtain ⟨j,x,m,u,bj,jk,r⟩ := ih w1 b k1 a1 r1 t
        exact ret _ _ m u (bj.trans d) (Nat.le_trans jk h) r
      obtain ⟨j,x,m,u,bj,jk,r⟩ := ih w1 b k1 a2 r2 t
      exact ret _ _ m u (bj.trans d) (Nat.le_trans jk h) r
    obtain ⟨j,y,d,c,h,k,b⟩ := ih w1 b s m u v
    exact ret j y d c h k b

end
end MC.Cut.Strip.Portals
