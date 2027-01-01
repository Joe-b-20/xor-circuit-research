import Bundle88
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

/-- Keep position 2 at position 4 as well. This makes the entire projection
at 3 available at 4 when the fourth position vanishes. -/
def window (i : Nat) := Zones.footprint i ||| (if i = 4 then stripe 2 else 0)
def seeAt (i : Nat) (x : Mask) := x &&& window i
def pairAt (i : Nat) (g : Gate) : Gate := (seeAt i g.1,seeAt i g.2)
theorem linear (i : Nat) (g : Gate) : val (pairAt i g) = seeAt i (val g) := by
  simp only [pairAt,seeAt,val];bv_decide
theorem dest (s : i ∈ positions) (a : x ∈ primary (col i)) : seeAt i x = x := by
  have t : ∀ j ∈ positions, (primary (col j)).all fun u => seeAt j u == u := by native_decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (t i s) x a)

theorem someLane (h : x ≠ 0) : ∃ j ∈ positions, nib j x ≠ 0 := by
  apply Classical.byContradiction;intro n
  have d (i : Nat) (a : i ∈ positions) : x &&& stripe i = 0 := by
    have u : nib i x = 0 := Classical.byContradiction fun e => n ⟨i,a,e⟩
    simpa using extract i a x 0 (u.trans (nib0 i).symm)
  have d0 := d 0 (by decide);have d1 := d 1 (by decide)
  have d2 := d 2 (by decide);have d3 := d 3 (by decide)
  have d4 := d 4 (by decide);have d5 := d 5 (by decide)
  have d6 := d 6 (by decide);have d7 := d 7 (by decide)
  unfold stripe at *;bv_decide

theorem intact (s : i ∈ positions) (a : Pure x) (b : seeAt i x ≠ 0) : seeAt i x = x := by
  have h : x ≠ 0 := by intro m;exact b (by simp [seeAt,m])
  obtain ⟨j,u,t⟩ := someLane h
  have r := a j u t
  have z : ∀ l ∈ positions, ∀ k ∈ positions,
      stripe k &&& window l = stripe k ∨ stripe k &&& window l = 0 := by native_decide
  unfold localTo at r;unfold seeAt at b ⊢
  rcases z _ s _ u with e|e <;> bv_decide

theorem baseMem (p : Valid F) (s : i ∈ positions) (m : x ∈ stage F) :
    seeAt i x = 0 ∨ seeAt i x ∈ stage F := by
  by_cases h : seeAt i x = 0
  · exact .inl h
  rw [intact s ((stageInfo p.fr).2.2.1 _ m) h];exact .inr m

theorem sameView (d : dropHigh i) (v : x &&& paidMask i = 0) :
    seeAt i x = seeAt (i-1) x ∧ seeAt i x &&& stripe i = 0 := by
  have a : i = 1 ∨ i = 4 := by simpa [dropHigh] using d
  have g : window i = window (i-1) ||| stripe i := by rcases a with rfl|rfl <;> decide
  rw [(freeAt a).2.1] at v
  unfold seeAt;bv_decide

def live (F : List Gate) (i : Nat) (g : Gate) : Bool :=
  seeAt i g.1 != 0 && seeAt i g.2 != 0 && seeAt i (val g) != 0 &&
    !(stage F).contains (seeAt i (val g))

def payAt (F : List Gate) (i : Nat) (g : Gate) := privateAt F i g && live F i g
def sliced (F : List Gate) (i : Nat) (G : List Gate) := (G.filter (payAt F i)).map (pairAt i)
def plan (F : List Gate) : Bundle.Plan := ⟨F,fun i => sliced F i F⟩

def Supports (F : List Gate) (i : Nat) :=
  ∀ x ∈ box (stage F) i F, usedAt F i x → seeAt i x ∈ Bundle.supply (plan F) i

theorem fromStage (p : Valid F) (s : i ∈ positions) (m : x ∈ stage F) :
    seeAt i x ∈ Bundle.supply (plan F) i := by
  rcases baseMem p s m with h|h
  · rw [h];exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl h))

theorem run (p : Valid F) (s : i ∈ positions) (b : Supports F i) (a : G ⊆ F) (w : wellFormed G) :
    containsAll (Bundle.supply (plan F) i) (sliced F i G) ∧
    ∀ x ∈ wires G, usedAt F i x → seeAt i x ∈ (sliced F i G).map val ++ Bundle.supply (plan F) i := by
  induction G with
  | nil =>
    exact ⟨True.intro,fun _ m _ => fromStage p s ((stageInfo p.fr).1 m)⟩
  | cons g G ih =>
    obtain ⟨m,t⟩ := List.cons_subset.mp a
    obtain ⟨⟨l,r⟩,q⟩ := wf_cons.mp w
    obtain ⟨u,k⟩ := ih t q
    have eq : sliced F i (g::G) = if payAt F i g then pairAt i g :: sliced F i G else sliced F i G := by
      rw [sliced,List.filter_cons];split <;> rfl
    rw [eq];split
    next h =>
      have v := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
      obtain ⟨l1,r1⟩ := p.closed g m _ s v
      refine ⟨⟨k _ l l1,k _ r r1,u⟩,?_⟩
      intro x y e
      rw [List.map_cons,List.cons_append,linear]
      rcases List.mem_cons.mp y with rfl|y
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (k _ y e)
    next h =>
      refine ⟨u,?_⟩
      intro x y v
      rcases List.mem_cons.mp y with rfl|y
      · by_cases z : val g ∈ box (stage F) i F
        · exact List.mem_append.mpr (.inr (b _ z v))
        obtain ⟨l1,r1⟩ := p.closed g m _ s v
        have e : seeAt i (val g) = seeAt i g.1 ^^^ seeAt i g.2 := (linear i g).symm
        by_cases d : seeAt i g.1 = 0
        · simpa [e,d] using k _ r r1
        by_cases f : seeAt i g.2 = 0
        · simpa [e,f] using k _ l l1
        by_cases j : seeAt i (val g) = 0
        · rw [j];exact List.mem_append.mpr (.inr List.mem_cons_self)
        have t : seeAt i (val g) ∈ stage F := by
          apply Classical.byContradiction;intro n
          exact h (by simp [payAt,privateAt,v,z,live,n];exact ⟨⟨d,f⟩,j⟩)
        exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl t))))
      exact k _ y v

end
end MC.Cut.Strip.Lens
