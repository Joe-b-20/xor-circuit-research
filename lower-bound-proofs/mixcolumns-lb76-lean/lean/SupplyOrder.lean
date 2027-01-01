import SupplyModel
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000
abbrev down (x : Mask) : V := x.truncate 7
theorem lin (x y : Mask) : down (x ^^^ y) = down x ^^^ down y := by
  unfold down V;bv_decide

def why (I L : List V) (t : V → T) (x : V) :=
  (I.any fun a => I.contains (x ^^^ a)) ∨
  ∃ y ∈ L, t y < t x ∧ (x ^^^ y ∈ I ∨ ∃ z ∈ L, t z < t x ∧ x = y ^^^ z)

structure Clock (I L : List V) (t : V → T) : Prop where
  nd : L.Nodup
  range : ∀ x ∈ L, (t x).toNat < L.length
  reasons : ∀ x ∈ L, why I L t x

variable {J : Word} {E : List Gate} {I R L : List V} {t : V → T}
theorem time (w : containsAll J E) (n : E.length ≤ 12) (s : J.map down ⊆ I) :
    ∃ L t, Clock I L t ∧ L.length ≤ E.length ∧
      ∀ x ∈ E.map val ++ J, down x ∈ L ∨ down x ∈ I := by
  induction E with
  | nil =>
    exact ⟨[],fun _ => 0,by constructor <;> simp,by simp,fun _ m =>
      Or.inr (s (List.mem_map_of_mem (by simpa using m)))⟩
  | cons g E ih =>
    rw [List.length_cons] at n
    obtain ⟨L,t,k,d,q⟩ := ih w.2.2 (by omega)
    let x := down (val g)
    let r : V → T := fun y => if y = x then BitVec.ofNat 4 L.length else t y
    by_cases e : x ∈ L ∨ x ∈ I
    · refine ⟨L,t,k,by rw [List.length_cons];omega,?_⟩
      intro a m
      rcases List.mem_cons.mp m with rfl|b
      · exact e
      exact q _ b
    have h : (r x).toNat = L.length := by
      simp only [r,if_pos rfl,BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have sub : ∀ y ∈ L, r y = t y := by
      intro y u;exact if_neg (fun (i : y = x) => e (.inl (i ▸ u)))
    have lt : ∀ y ∈ L, r y < r x := by
      intro y u;rw [BitVec.lt_def,h,sub _ u];exact k.range y u
    refine ⟨x::L,r,⟨List.nodup_cons.mpr ⟨fun u => e (.inl u),k.nd⟩,?_,?_⟩,
      Nat.succ_le_succ d,?_⟩
    · intro y u
      rw [List.length_cons]
      rcases List.mem_cons.mp u with rfl|b
      · omega
      rw [sub _ b];exact Nat.lt_succ_of_lt (k.range _ b)
    · intro y u
      rcases List.mem_cons.mp u with rfl|b
      · have z : x = down g.1 ^^^ down g.2 := lin _ _
        have l : x ^^^ down g.1 = down g.2 := by rw [z];bv_decide
        have o : x ^^^ down g.2 = down g.1 := by rw [z];bv_decide
        rcases q _ w.1 with a|a <;> rcases q _ w.2.1 with b|b
        · exact .inr ⟨_,List.mem_cons_of_mem _ a,lt _ a,.inr ⟨_,List.mem_cons_of_mem _ b,lt _ b,z⟩⟩
        · exact .inr ⟨_,List.mem_cons_of_mem _ a,lt _ a,.inl (by rw [l];exact b)⟩
        · exact .inr ⟨_,List.mem_cons_of_mem _ b,lt _ b,.inl (by rw [o];exact a)⟩
        exact .inl (List.any_eq_true.mpr ⟨_,a,List.contains_iff_mem.mpr (by rw [l];exact b)⟩)
      rcases k.reasons y b with a|⟨v,m,c,f⟩
      · exact .inl a
      rw [←sub _ m,←sub _ b] at c
      refine .inr ⟨v,List.mem_cons_of_mem _ m,c,?_⟩
      rcases f with j|⟨z,u,a,i⟩
      · exact .inl j
      rw [←sub _ u,←sub _ b] at a
      exact .inr ⟨z,List.mem_cons_of_mem _ u,a,i⟩
    intro y u
    rcases List.mem_cons.mp u with rfl|v
    · exact .inl List.mem_cons_self
    exact (q _ v).imp_left (List.mem_cons_of_mem _)

def works (I : List V) (N : Nodes) :=
  N.all fun p => (I.any fun x => I.contains (p.1 ^^^ x)) ||
    N.any (fun q => decide (q.2 < p.2) && (I.contains (p.1 ^^^ q.1) ||
       N.any fun r => decide (r.2 < p.2) && p.1 == q.1 ^^^ r.1))

theorem encode (k : Clock I L t) (N : Nodes)
    (use : ∀ x ∈ L, ticked t x ∈ N) (only : ∀ p ∈ N, p.1 ∈ L ∧ p.2 = t p.1) :
    works I N := by
  apply List.all_eq_true.mpr
  intro p m
  obtain ⟨b,d⟩ := only _ m
  apply Bool.or_eq_true_iff.mpr
  rcases k.reasons _ b with v|⟨y,h,a,c⟩
  · exact .inl v
  rw [←d] at a
  refine .inr (List.any_eq_true.mpr ⟨_,use y h,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true a,Bool.or_eq_true_iff.mpr ?_⟩⟩)
  rcases c with q|⟨z,l,e,r⟩
  · exact .inl (List.contains_iff_mem.mpr q)
  rw [←d] at e
  exact .inr (List.any_eq_true.mpr ⟨_,use z l,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true e,beq_iff_eq.mpr r⟩⟩)

theorem pad (k : Clock I L t) (n : L.length ≤ 12) (e : R.Nodup) (d : R.length = 10)
    (m : R ⊆ L) (u : 30 ∈ R) :
    ∃ x y : V, x ≤ y ∧ works I ((R ++ [x,y]).map (ticked t)) := by
  let H := L.filter fun x => !R.contains x
  have z : H.length ≤ 2 := by have := partition e k.nd m;unfold H;omega
  have a : ∃ x y : V, x ≤ y ∧ H ⊆ [x,y] ∧ [x,y] ⊆ L := by
    have l : H ⊆ L := fun _ v => (List.mem_filter.mp v).1
    have h := m u
    generalize H = S at z l ⊢
    match S with
    | [] => exact ⟨30,30,by decide,List.nil_subset _,by simpa using h⟩
    | [x] => exact ⟨x,x,by exact BitVec.le_refl _,by simp,by simpa using l⟩
    | [x,y] =>
      by_cases t : x ≤ y
      · exact ⟨x,y,t,List.Subset.refl _,l⟩
      have p : [x,y].Perm [y,x] := .swap _ _ _
      exact ⟨y,x,by unfold V at *; bv_decide,p.subset,p.symm.subset.trans l⟩
    | _::_::_::_ => simp at z
  obtain ⟨x,y,j,b,c⟩ := a
  refine ⟨x,y,j,encode k _ ?_ ?_⟩
  · intro v w
    apply List.mem_map_of_mem
    by_cases f : v ∈ R
    · exact List.mem_append.mpr (.inl f)
    exact List.mem_append.mpr (.inr (b (List.mem_filter.mpr ⟨w,by simp [f]⟩)))
  intro v w
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp w
  exact ⟨List.mem_append.mp h |>.elim (fun a => m a) (fun a => c a),rfl⟩
end MC.Cut.Strip.Supply
