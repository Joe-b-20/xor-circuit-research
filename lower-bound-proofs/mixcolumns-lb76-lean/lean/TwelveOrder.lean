import TwelveModel
namespace MC.Cut.Strip.Twelve
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
variable {F G : List Gate} {J : Word} {g : Gate} {x : Mask}
open Joint

def pack (x : Mask) : V := (if x.getLsbD 0 then 1 else 0) ^^^
    (if x.getLsbD 8 then 2 else 0) ^^^ (if x.getLsbD 16 then 4 else 0) ^^^
    (if x.getLsbD 24 then 8 else 0) ^^^ (if x.getLsbD 7 then 16 else 0) ^^^
    (if x.getLsbD 15 then 32 else 0) ^^^ (if x.getLsbD 23 then 64 else 0)

theorem linearPack (x y : Mask) : pack (x ^^^ y) = pack x ^^^ pack y := by
  unfold pack V; bv_decide
theorem paidPack (x : Mask) (h : ¬free (pack x)) : low x ≠ 0 := by
  unfold free pack V Joint.low stripe at *; bv_decide

def Known (L : List V) (x : V) := free x ∨ x ∈ L

/-- Newest first, skipping free and repeated values. -/
inductive Ordered : List V → Prop where
  | nil : Ordered []
  | cons {L : List V} {a b : V} : Ordered L → Known L a → Known L b →
    ¬ Known L (a ^^^ b) → Ordered ((a ^^^ b)::L)

theorem compress (w : wellFormed F) (s : Sealed J F) :
    ∃ L : List V, Ordered L ∧ L.length ≤ area J F ∧
      ∀ x ∈ wires F, x ∈ J → Known L (pack x) := by
  induction F with
  | nil =>
    have z : inputs.all fun x => free (pack x) := by native_decide
    exact ⟨[],.nil,Nat.zero_le _,fun _ m _ => .inl (List.all_eq_true.mp z _ m)⟩
  | cons g F ih =>
    obtain ⟨⟨l,r⟩,wf⟩ := wf_cons.mp w
    obtain ⟨L,k,n,q⟩ := ih wf (fun _ h => s _ (List.mem_cons_of_mem _ h))
    by_cases p : val g ∈ J ∧ ¬ Known L (pack (val g))
    · obtain ⟨t,e⟩ := p
      have y : region J g := Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr t,
        bne_iff_ne.mpr (paidPack _ (fun h => e (.inl h)))⟩
      obtain ⟨a,b⟩ := s g List.mem_cons_self t
      refine ⟨pack (val g)::L,?_,?_,?_⟩
      · rw [val,linearPack] at e ⊢
        exact .cons k (q _ l a) (q _ r b) e
      · rw [area,List.filter_cons,if_pos y,List.length_cons,List.length_cons]
        exact Nat.succ_le_succ n
      intro x m i
      rcases List.mem_cons.mp m with rfl|u
      · exact .inr List.mem_cons_self
      exact (q x u i).imp_right (fun c => List.mem_cons_of_mem _ c)
    refine ⟨L,k,?_,?_⟩
    · unfold area at *
      rw [List.filter_cons];split
      · rw [List.length_cons];omega
      exact n
    intro x m i
    rcases List.mem_cons.mp m with rfl|u
    · exact Classical.byContradiction (fun v => p ⟨i,v⟩)
    exact q x u i

def Reason (L : List V) (t : V → T) (x : V) :=
  cheap x ∨ ∃ y ∈ L, t y < t x ∧ (free (x ^^^ y) ∨ ∃ z ∈ L, t z < t x ∧ x = y ^^^ z)
structure Timed (L : List V) (t : V → T) : Prop where
  nd : L.Nodup
  useful : ∀ x ∈ L, ¬free x
  range : ∀ x ∈ L, (t x).toNat < L.length
  order : L.Pairwise (fun x y => t y < t x)
  reasons : ∀ x ∈ L, Reason L t x

theorem clock {L : List V} (k : Ordered L) (n : L.length ≤ 11) : ∃ t, Timed L t := by
  induction k with
  | nil => exact ⟨fun _ => 0,by constructor <;> simp⟩
  | @cons L a b k u v f ih =>
    rw [List.length_cons] at n
    obtain ⟨t,h⟩ := ih (by omega)
    let x := a ^^^ b
    let r : V → T := fun y => if y = x then BitVec.ofNat 4 L.length else t y
    have l : (r x).toNat = L.length := by
      simp only [r,if_pos rfl,BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have m : x ∉ L := fun z => f (.inr z)
    have sub : ∀ y ∈ L, r y = t y := fun y j => if_neg (fun (e : y = x) => m (e ▸ j))
    have lt : ∀ y ∈ L, r y < r x := by
      intro y j
      rw [BitVec.lt_def,l,sub y j]; exact h.range y j
    refine ⟨r,List.nodup_cons.mpr ⟨m,h.nd⟩,?_,?_,?_,?_⟩
    · intro y j
      rcases List.mem_cons.mp j with rfl|z
      · exact fun w => f (.inl w)
      exact h.useful y z
    · intro y j
      rw [List.length_cons]
      rcases List.mem_cons.mp j with rfl|z
      · change (r x).toNat < _;rw [l];omega
      rw [sub y z];exact Nat.lt_succ_of_lt (h.range y z)
    · apply List.pairwise_cons.mpr
      refine ⟨lt,?_⟩
      have p := h.order
      rw [List.pairwise_iff_getElem] at p ⊢
      intro i j a b c
      rw [sub _ (List.getElem_mem _),sub _ (List.getElem_mem _)]
      exact p i j a b c
    intro y j
    rcases List.mem_cons.mp j with rfl|z
    · rcases u with u|u <;> rcases v with v|v
      · exact .inl ((show ∀ a b : V, free a → free b → cheap (a ^^^ b) by native_decide) _ _ u v)
      · exact .inr ⟨b,List.mem_cons_of_mem _ v,lt _ v,.inl (by rw [show a ^^^ b ^^^ b = a by unfold V;bv_decide];exact u)⟩
      · exact .inr ⟨a,List.mem_cons_of_mem _ u,lt _ u,.inl (by
          rw [show a ^^^ b ^^^ a = b by bv_decide];exact v)⟩
      exact .inr ⟨a,List.mem_cons_of_mem _ u,lt _ u,.inr ⟨b,List.mem_cons_of_mem _ v,lt _ v,rfl⟩⟩
    rcases h.reasons y z with q|⟨w,p,a,s⟩
    · exact .inl q
    rw [← sub _ z,← sub _ p] at a
    refine .inr ⟨w,List.mem_cons_of_mem _ p,a,?_⟩
    rcases s with b|⟨d,e,r1,r2⟩
    · exact .inl b
    rw [← sub _ z,← sub _ e] at r1
    exact .inr ⟨d,List.mem_cons_of_mem _ e,r1,r2⟩
end MC.Cut.Strip.Twelve
