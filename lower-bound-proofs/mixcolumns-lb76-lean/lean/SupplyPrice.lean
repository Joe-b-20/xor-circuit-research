import SupplyAll
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
variable {G Q : List Gate} {I J S : Word} {A : Terms} {r : Dict} {d : Nat}

def choose4 (k : Nib) (x y z u : Mask) :=
  (if k.getLsbD 0 then x else 0) ^^^ (if k.getLsbD 1 then y else 0) ^^^
  (if k.getLsbD 2 then z else 0) ^^^ (if k.getLsbD 3 then u else 0)

theorem testRows (k : Nib) (b : ∀ t ∈ A, tests t.1 k) :
    choose4 k (read A 0) (read A 1) (read A 2) (read A 3) = 0 := by
  induction A with
  | nil => simp [choose4,read]
  | cons a A ih =>
    obtain ⟨v,w⟩ := List.forall_mem_cons.mp b
    have i := ih w
    simp only [tests,even,choose4,read,List.foldr_cons] at v i ⊢
    bv_decide

theorem needLabels (h : hit A) (s : ∀ t ∈ A, inside t.1 r) (ev : ∀ t ∈ A, even t.1) :
    Zones.feeds r := by
  apply Classical.byContradiction;intro q
  obtain ⟨k,t,v⟩ := List.any_eq_true.mp (separate r q)
  have c := (Bool.and_eq_true_iff.mp v).1
  have w (x) (m : x ∈ A) : tests x.1 k := by
    have y := List.all_eq_true.mp c x.1.toNat (List.mem_range.mpr x.1.isLt)
    simp only [(show ∀ z : Nib, BitVec.ofNat 4 z.toNat = z by decide) x.1,
      decide_eq_true (s _ m),ev _ m,Bool.and_true,Bool.not_true,Bool.false_or] at y
    exact y
  have y := testRows k w
  have m : ∀ i ∈ List.range 4, read A i &&& imageMask =
      (([0x8888,0x888800,0x88880000,0x88000088] : Word)[i]?.getD 0) :=
    fun i a => (h i a).trans ((show ∀ i ∈ List.range 4, Joint.rowAt (col 4) (4+8*i) &&& imageMask =
      (([0x8888,0x888800,0x88880000,0x88000088] : Word)[i]?.getD 0) by native_decide) _ a)
  have a : read A 0 &&& imageMask = 0x8888 := m 0 (by decide)
  have b : read A 1 &&& imageMask = 0x888800 := m 1 (by decide)
  have d : read A 2 &&& imageMask = 0x88880000 := m 2 (by decide)
  have e : read A 3 &&& imageMask = 0x88000088 := m 3 (by decide)
  simp only [candidates,List.mem_cons,List.not_mem_nil,choose4,imageMask] at t y a b d e
  bv_decide

theorem noFree : ∀ r : Dict, cost r ≤ R Kind.first r → ¬Zones.feeds r := by native_decide

def offer (S : Word) (d : Nat) :=
   ∃ A : Terms, ∃ r : Dict, hit A ∧ (∀ t ∈ A, t.2 ∈ S ∧ inside t.1 r) ∧
     A.length ≤ 5 ∧ (A.length = 5 → narrow r ∧ (Zones.feeds r → 2 ≤ d))

theorem offerFrom (w : containsAll J Q) (out : primary (col 4) ⊆ Q.map val ++ J)
    (a : ∀ x ∈ I, Pure x) (s : Permits I J 4)
    (b : ∀ x ∈ J, nib 4 x = 0 → x ∈ S)
    (v : L Kind.first (book 4 I) + Q.length ≤ 10+d)
    (m : d ≤ 1 ∨ d = 2 ∧ book 4 I ∈ Back.nearSet) : offer S d := by
  obtain ⟨C,D,h,n,u⟩ := factor w out
  rw [show (col 4).length = 4 by rfl] at u
  have t : ∀ x ∈ primary C, nib 4 x ≠ 0 → localTo 4 x ∧ x ∈ I := by
    intro x p l
    rcases s _ (h.src p) with e|e
    · exact ⟨a _ e _ (by decide) l,e⟩
    rw [(freeAt (j:=4) (.inr rfl)).2.1] at e
    exact (l (vanish (by decide) e)).elim
  have eq : mat (tile 4 4 C) = sameBit := by
    rw [see,← (facts 4 (by decide)).1]
    unfold view;rw [h.mat,h.mat,h.mat,h.mat]
  let r := book 4 (D.map val ++ side (col 4))
  have cv : cover (book 4 I) r (tile 4 4 C) := by
    intro x m
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,e⟩ := List.mem_filter.mp l
    exact ⟨booked 4 (t _ (List.mem_map_of_mem (f:=Prod.fst) l) (bne_iff_ne.mp e)).2,
      booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have nd := tileND (j:=4) (by decide) n (fun _ p l => (t _ p l).1)
  have c : cost r ≤ D.length := by
    have y := charges h.run 4
    rw [(facts 4 (by decide)).2.2.2.1,Nat.add_zero] at y;exact y
  have k : (tile 4 4 C).length + (terms C).length = C.length := by
    simpa only [ext,terms,List.length_map] using splitSize 4 point C
  have p0 : (terms C).length ≤ 5 ∧ ((terms C).length = 5 → narrow r ∧ (Zones.feeds r → 2 ≤ d)) := by
    rcases m with y|⟨y,p⟩
    · have a1 := sound (verified Kind.first) (growing Kind.first) eq (nonzero _ _ _) nd cv
      have a2 := (budgets r).2.2.2.1
      simp only [price,due] at a1
      exact ⟨by omega,fun h => ⟨tightPrice r (by omega),fun f => (noFree r (by omega) f).elim⟩⟩
    obtain ⟨l,f⟩ := priceA p eq (nonzero _ _ _) nd cv
    exact ⟨by omega,fun h => ⟨f (by omega),fun _ => by omega⟩⟩
  have rows : Supply.hit (terms C) := by
    intro i m
    rw [rows4 i m (fun _ p l => (t _ p l).1),sameRows h.mat]
  refine ⟨_,r,rows,?_,p0⟩
  intro x l
  obtain ⟨p,f,rfl⟩ := List.mem_map.mp l
  obtain ⟨l,e⟩ := List.mem_filter.mp f
  exact ⟨b _ (h.src (List.mem_map_of_mem (f:=Prod.fst) l)) (beq_iff_eq.mp e),
    booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩

end MC.Cut.Strip.Supply
