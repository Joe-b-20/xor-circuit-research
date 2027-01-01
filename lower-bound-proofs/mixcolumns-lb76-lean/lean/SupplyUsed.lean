import SupplyTrack
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 7500000
set_option maxRecDepth 18000
variable {G : List Gate} {I : Word} {x : Mask}


def remains (I : Word) := I.filter fun x => nib 2 x == 0 && nib 7 x == 0
theorem slim {B : Board} (i : Nat) (v : i = 2 ∨ i = 7) (k : (tile i 3 B).length ≤ 3) :
    small (0::(primary B ++ remains I)) i := by
  let L := (primary B).filter fun x => nib i x != 0
  have n : L.length ≤ 3 := by
    have y : L = (B.filter fun x => nib i x.1 != 0).map Prod.fst := by
      simp [L,primary,List.filter_map,Function.comp_def]
    rw [y,List.length_map];simpa only [tile,List.length_map] using k
  have smallL : small L i := by
    have test : ∀ x y z : Nib, Right.narrow (flag x ||| (flag y ||| (flag z ||| 0))) := by native_decide
    generalize L = T at n ⊢
    match T with
    | [] => exact test 0 0 0
    | [x] => exact test (nib i x) 0 0
    | [x,y] => exact test (nib i x) (nib i y) 0
    | [x,y,z] => exact test (nib i x) (nib i y) (nib i z)
    | _::_::_::_::_ => simp at n
  apply limited smallL
  intro x h
  by_cases d : nib i x = 0
  · rw [d,inside,show flag 0 = 0 by decide];simp
  rcases List.mem_cons.mp h with rfl|u
  · exact (d (nib0 _)).elim
  rcases List.mem_append.mp u with a|a
  · exact booked i (List.mem_filter.mpr ⟨a,bne_iff_ne.mpr d⟩)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp a).2
  rcases v with rfl|rfl
  · exact (d (beq_iff_eq.mp a)).elim
  exact (d (beq_iff_eq.mp b)).elim

theorem more {J : Word} (w : containsAll I G) (h : I ⊆ J) : containsAll J G := by
  induction G with
  | nil => exact True.intro
  | cons g G ih =>
    exact ⟨List.mem_append.mpr ((List.mem_append.mp w.1).imp_right fun a => h a),
      List.mem_append.mpr ((List.mem_append.mp w.2.1).imp_right fun a => h a),ih w.2.2⟩

theorem reduce13 (w : containsAll I G) (out : primary (col 3) ⊆ G.map val ++ I)
    (pure : basic I) (smallG : G.length = 13) (z0 : (0:Mask) ∈ I) :
    ∃ J : Word, containsAll J G ∧ primary (col 3) ⊆ G.map val ++ J ∧ basic J ∧
      small J 7 ∧ small J 2 ∧ (0:Mask) ∈ J ∧ remains I ⊆ J := by
  obtain ⟨B,D,f,d,n,runs⟩ := track w out
  rw [show (col 3).length = 4 from rfl] at n runs
  have p := fun x u => pure.1 x (f.src u)
  let r := book 3 (D.map val ++ side (col 3))
  have cv (i : Nat) : cover (book i I) r (tile i 3 B) := by
    intro t u
    obtain ⟨a,s,rfl⟩ := List.mem_map.mp u
    have l := (List.mem_filter.mp s).1
    exact ⟨booked i (f.src (List.mem_map_of_mem (f:=Prod.fst) l)),
      booked 3 (f.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have eq (i : Nat) : mat (tile i 3 B) = view i 3 (col 3) := by
    rw [see];unfold view;rw [f.mat,f.mat,f.mat,f.mat]
  have h : 3 ∈ positions := by decide
  obtain ⟨a,b,c,z,_,_⟩ := facts 3 h
  have size : (tile 3 3 B).length + (tile 2 3 B).length + (tile 7 3 B).length + cost r ≤
      D.length+B.length := by
    have l := charges f.run 3
    rw [z,Nat.add_zero] at l
    change cost r ≤ D.length at l
    have y := sparse h p
    unfold uses lanes at y
    simp only [show Cut.extra 3 by decide,if_true,show prev 3 = 2 by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y;omega
  have n0 := sound (verified Kind.free) (growing Kind.free) ((eq 3).trans a)
    (nonzero _ _ _) (distinct h d p) (cv 3)
  have q := sound (show certified unitRate 5 sameBit from by native_decide) unitUp
    ((eq 3).trans a) (nonzero _ _ _) (distinct h d p) (cv 3)
  have e2 : view 2 3 (col 3) = nextBit := b
  have n1 := sound (verified Kind.start) (growing Kind.start) ((eq 2).trans e2)
    (nonzero _ _ _) (distinct (by decide) d p) (cv 2)
  have n2 := sound (verified Kind.start) (growing Kind.start) ((eq 7).trans (c (by decide)))
    (nonzero _ _ _) (distinct (by decide) d p) (cv 7)
  have l := budgets (book 3 I)
  have l2 := budgets (book 2 I)
  have l7 := budgets (book 7 I)
  have v := budgets r
  have pr : ∀ r : Dict, R Kind.start r ≤ 1 ∧ (has4 r → 6 + R Kind.start r ≤ cost r) ∧
      R Kind.first r + R Kind.start r ≤ cost r := by native_decide
  have k := pr r
  have n3 := sound (verified Kind.first) (growing Kind.first) ((eq 3).trans a)
    (nonzero _ _ _) (distinct h d p) (cv 3)
  simp only [price,due] at n0 n1 n2 n3
  rw [ownZero pure,show L Kind.first 0 = 0 by native_decide] at n3
  rw [ownZero pure,unitRate] at q

  have bounds : D.length+B.length = G.length+4 ∧
      (tile 2 3 B).length ≤ 3 ∧ (tile 7 3 B).length ≤ 3 := by
    split at q
    next g => have := k.2.1 (g.resolve_left (by simp));omega
    omega
  obtain ⟨w',s'⟩ := runs bounds.1
  let J := (0:Mask)::(primary B ++ remains I)
  have sub : J ⊆ I := List.cons_subset.mpr ⟨z0,List.append_subset.mpr
    ⟨f.src,fun _ m => (List.mem_filter.mp m).1⟩⟩
  have inJ : primary B ⊆ J := fun _ m => List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m))
  exact ⟨J,more w' inJ,fun _ m => List.mem_append.mpr
    ((List.mem_append.mp (s' m)).imp_right (fun t => inJ t)),
    ⟨fun _ m => pure.1 _ (sub m),fun i a _ m => pure.2 i a _ (sub m)⟩,
    slim 7 (.inr rfl) bounds.2.2,slim 2 (.inl rfl) bounds.2.1,List.mem_cons_self,
    fun _ m => List.mem_cons_of_mem _ (List.mem_append.mpr (.inr m))⟩
#print axioms reduce13
end MC.Cut.Strip.Supply
