import LensLedger
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

theorem uniq {L : List Nat} (b : L.length ≤ 1) (u : i ∈ L) (v : j ∈ L) : i = j := by
  cases L with
  | nil => contradiction
  | cons k t =>
    have a : t = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at b;omega)
    simp [a] at u v;exact u.trans v.symm

theorem rare {L : List Nat} (d : L.Nodup)
    (h : ∀ i ∈ L, ∀ j ∈ L, i < j → False) : L.length ≤ 1 := by
  cases L with
  | nil => decide
  | cons i t =>
    cases t with
    | nil => simp
    | cons j t =>
      have k : i ≠ j := fun e => (List.nodup_cons.mp d).1 (by rw [e];simp)
      have a := h i (by simp) j (by simp)
      have b := h j (by simp) i (by simp)
      by_cases r : i < j
      · exact (a r).elim
      exact (b (by omega)).elim

theorem pairWindow (s : i ∈ positions) (t : j ∈ positions) (l : i < j) :
    ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∨
    ∃ k ∈ positions, window i &&& window j &&& stripe k = window i &&& window j := by
  have r : ∀ a ∈ positions, ∀ b ∈ positions, a < b →
      ((a = 0 ∧ b = 1) ∨ (a = 3 ∧ b = 4)) ∨
      (positions.any fun k => window a &&& window b &&& stripe k == window a &&& window b) := by
    native_decide
  rcases r _ s _ t l with a|a
  · exact .inl a
  obtain ⟨k,u,v⟩ := List.any_eq_true.mp a
  exact .inr ⟨k,u,beq_iff_eq.mp v⟩

theorem charged (s : i ∈ positions) (v : usedAt F i (val g)) (n : val g ∉ stage F) :
    place F (val g) i ∈ usesAt F g := by
  by_cases b : val g ∈ box (stage F) i F
  · have d : dropHigh i := by
      apply Classical.byContradiction;intro e
      have z := (boxInfo (stage F) i F).2.1
      rw [if_neg e] at z
      exact n (z ▸ b)
    have r : i=1 ∨ i=4 := by simpa [dropHigh] using d
    have o : i-1 ∈ positions := by rcases r with rfl|rfl <;> decide
    have a : ¬dropHigh (i-1) := by rcases r with rfl|rfl <;> decide
    have m : usedAt F (i-1) (val g) := by
      rcases r with rfl|rfl
      · exact borrowed (i:=0) (.inl rfl) b v
      exact borrowed (i:=3) (.inr rfl) b v
    have z := (boxInfo (stage F) (i-1) F).2.1
    rw [if_neg a] at z
    rw [place,if_pos ⟨d,b⟩]
    exact List.mem_filter.mpr ⟨o,by simp [privateAt,m,z,n]⟩
  rw [place,if_neg (by simp [b])]
  exact List.mem_filter.mpr ⟨s,by simp [privateAt,v,b]⟩

def Quiet (F : List Gate) (x : Mask) := ∀ g ∈ F, val g = x → weightAt F g ≤ 1

theorem noShift (p : Valid F) (s : i ∈ positions) (t : j ∈ positions) (l : i < j)
    (m : x ∈ wires F) (u : usedAt F i x) (v : usedAt F j x) (q : Quiet F x) :
    x ∈ stage F ∨ ((i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)) ∧ x ∈ box (stage F) j F := by
  by_cases n : x ∈ stage F
  · exact .inl n
  have z := (List.mem_append.mp m).resolve_right (fun a => n ((stageInfo p.fr).1 a))
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp z
  have w := q _ h rfl
  unfold weightAt at w
  have y := uniq (L:=usesAt F g) (by omega) (charged s u n) (charged t v n)
  unfold place at y
  split at y
  next a =>
    have u : i=1 ∨ i=4 := by simpa [dropHigh] using a.1
    split at y <;> omega
  split at y
  next b =>
    have d : j=1 ∨ j=4 := by simpa [dropHigh] using b.1
    exact .inr ⟨by omega,b.2⟩
  omega

theorem prevOnly (p : Valid F) (a : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4))
    (m : x ∈ box (stage F) j F) (e : seeAt i x ≠ 0) : x &&& paidMask j = 0 := by
  have h : dropHigh j := by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have b := (boxInfo (stage F) j F).2.1
  rw [if_pos h] at b
  rcases b _ m with k|k
  · have s : i ∈ positions := by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have y := intact s ((stageInfo p.fr).2.2.1 _ k) e
    have z : window i &&& paidMask j = 0 := by rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    unfold seeAt at y;bv_decide
  exact k

theorem pairBlocked (p : Valid F) (m : g ∈ F)
    (q : Quiet F g.1) (r : Quiet F g.2) (s : i ∈ hits F g) (t : j ∈ hits F g) (l : i < j) :
    False := by
  obtain ⟨a,u⟩ := List.mem_filter.mp s
  obtain ⟨b,v⟩ := List.mem_filter.mp t
  simp only [payAt,privateAt,live,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',
    Bool.eq_false_iff] at u v
  obtain ⟨d1,e1⟩ := p.closed g m i a u.1.1
  obtain ⟨d2,e2⟩ := p.closed g m j b v.1.1
  have y := noShift p a b l (allWires p.ok.1 m (by simp [eqn] : g.1 ∈ eqn g)) d1 d2 q
  have z := noShift p a b l (allWires p.ok.1 m (by simp [eqn] : g.2 ∈ eqn g)) e1 e2 r
  by_cases h : (i = 0 ∧ j = 1) ∨ (i = 3 ∧ j = 4)
  · have d : dropHigh j := by rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    have b1 : g.1 ∈ box (stage F) j F := y.elim (fun k => (boxInfo _ _ _).1 k) And.right
    have b2 : g.2 ∈ box (stage F) j F := z.elim (fun k => (boxInfo _ _ _).1 k) And.right
    have c1 := prevOnly p h b1 u.2.1.1.1
    have c2 := prevOnly p h b2 u.2.1.1.2
    have c : val g &&& paidMask j = 0 := by unfold val;bv_decide
    exact v.1.2 (List.contains_iff_mem.mpr (acceptAll m b1 b2 d c p.ok.1 p.fr))
  obtain ⟨k,o,f⟩ := (pairWindow a b l).resolve_left h
  have y1 := y.resolve_right (fun w => h w.1)
  have z1 := z.resolve_right (fun w => h w.1)
  have d (x) (m : x ∈ stage F) (a1 : seeAt i x ≠ 0) (a2 : seeAt j x ≠ 0) :
      x &&& stripe k = x := by
    have d := intact a ((stageInfo p.fr).2.2.1 _ m) a1
    have e := intact b ((stageInfo p.fr).2.2.1 _ m) a2
    unfold seeAt at d e;bv_decide
  have c1 := d _ y1 u.2.1.1.1 v.2.1.1.1
  have c2 := d _ z1 u.2.1.1.2 v.2.1.1.2
  have c : val g &&& stripe k = val g := by unfold val;bv_decide
  exact v.1.2 (List.contains_iff_mem.mpr ((boxInfo _ _ _).1 (keepAll m y1 z1 (laneOf o c) p.ok.1 p.fr)))

end
end MC.Cut.Strip.Lens
