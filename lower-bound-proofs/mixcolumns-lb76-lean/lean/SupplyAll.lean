import SupplyBypass
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 8800000
set_option maxRecDepth 18000
variable {G : List Gate} {I S : Word} {A : Terms} {a : Nib} {u : Mask}

theorem headed (h : hit ((a,u)::A)) (n : A.length ≤ 3)
    (s : ∀ t ∈ A, t.2 ∈ S) (z0 : (0:Mask) ∈ S) :
    ∃ b c d v w z, lines a b c d u v w z ∧ v ∈ S ∧ w ∈ S ∧ z ∈ S := by
  have t (b c d : Nib) (v w z : Mask) (e : hit [(a,u),(b,v),(c,w),(d,z)]) :
      lines a b c d u v w z := by
    have k : ∀ i ∈ List.range 4, Joint.rowAt (col 4) (4+8*i) &&& imageMask =
       (([0x8888,0x888800,0x88880000,0x88000088] : Word)[i]?.getD 0) := by native_decide
    have f (i) (j : i ∈ List.range 4) := (e i j).trans (k i j)
    have q (i) : read [(a,u),(b,v),(c,w),(d,z)] i = xor4 a b c d u v w z i := by
      simp only [read,List.foldr_cons,List.foldr_nil,xor4];bv_decide
    rw [lines,←q,←q,←q,←q]
    exact ⟨f 0 (by decide),f 1 (by decide),f 2 (by decide),f 3 (by decide)⟩
  let L := A ++ List.replicate (3-A.length) ((0,0) : Nib × Mask)
  have l : L.length = 3 := by simp [L];omega
  have y : hit ((a,u)::L) := by
    intro i m
    have zero (n : Nat) : read (List.replicate n (0,0)) i = 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [List.replicate_succ]
        change ((if (0:Nib).getLsbD i then (0:Mask) else 0) ^^^ read _ i) = _
        rw [ih];simp
    change read (((a,u)::A) ++ _) i &&& imageMask = _
    unfold read
    rw [List.foldr_append]
    unfold read at zero
    rw [zero];exact h _ m
  have v : ∀ t ∈ L, t.2 ∈ S := by
    intro p q
    rcases List.mem_append.mp q with m|m
    · exact s _ m
    rw [(List.mem_replicate.mp m).2];exact z0
  generalize L = T at v l y
  match T with
  | [(b,x),(c,w),(d,z)] =>
    simp only [List.forall_mem_cons] at v
    exact ⟨_,_,_,_,_,_,t _ _ _ _ _ _ y,v.1,v.2.1,v.2.2.1⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

theorem allFour (wf : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (n : G.length = 13) (z0 : (0:Mask) ∈ I)
    (h : hit A) (s : ∀ t ∈ A, t.2 ∈ G.map val ++ I) :
    5 ≤ A.length := by
  apply Nat.le_of_not_gt;intro j
  obtain ⟨J,r,d,q,hi,lo,z,sub⟩ := reduce13 wf o p n z0
  have keep (x : Mask) (w : x ∈ G.map val ++ I) (v : nib 3 x ≠ 0) : x ∈ G.map val ++ J := by
    rcases List.mem_append.mp w with m|m
    · exact List.mem_append.mpr (.inl m)
    have b := p.1 _ m 3 (by decide) v
    refine List.mem_append.mpr (.inr (sub (List.mem_filter.mpr ⟨m,?_⟩)))
    simp only [Bool.and_eq_true,beq_iff_eq,localTo,stripe,nib] at b ⊢;bv_decide
  have used : ∀ t ∈ A, t.2 ∈ G.map val ++ J := by
    rintro ⟨a,u⟩ m
    have g : u ∈ G.map val ++ I := s _ m
    by_cases b : nib 3 u = 0
    · rcases List.mem_append.mp g with t|t
      · exact List.mem_append.mpr (.inl t)
      have b1 : nib 2 u = 0 ∨ nib 7 u = 0 := by
        by_cases v : nib 2 u = 0
        · exact .inl v
        have y := p.1 _ t 2 (by decide) v
        right;simp only [localTo,stripe,nib] at y ⊢;bv_decide
      have e := List.perm_cons_erase m
      have l := e.length_eq
      rw [List.length_cons] at l
      obtain ⟨b',c',d',v,w,x,w1,w2,w3,w4⟩ := headed (permHit e h) (by omega)
        (fun _ b => s _ (e.symm.subset (List.mem_cons_of_mem _ b))) (List.mem_append.mpr (.inr z0))
      obtain ⟨v1,v2,v3,_⟩ := forceOthers w1 b
      exact (foreignSignal r d q n hi lo b b1 w1 (keep _ w2 v1) (keep _ w3 v2)
        (keep _ w4 v3)).elim
    exact keep _ g b
  have := noFour r d q hi lo (by omega) z h used
  omega
#print axioms allFour
end MC.Cut.Strip.Supply
