import LastReader
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}
theorem decodedCost (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c) :
    (∃ P : List Gate, containsAll (0 :: stage F) P ∧
      exterior M (val a) ^^^ val c ∈ P.map val ++ 0 :: stage F ∧ P.length = 2) ∧
    (∀ P : List Gate, containsAll (0 :: stage F) P →
      exterior M (val a) ^^^ val c ∈ P.map val ++ 0 :: stage F → 2 ≤ P.length) := by
  let B := singleBlock r
  let t := exterior M (val a)
  obtain ⟨u,j,t',k,eq,mu,_,mt,_⟩ := d.mix
  obtain ⟨x,sx,hx,_⟩ := d.next
  obtain ⟨y,sy,hy,_⟩ := d.link
  have au : t ^^^ val a = u := by unfold t exterior;rw [eq.eq];bv_decide
  have cb : val c = val b ^^^ y := hy.eq
  have ba : val b = val a ^^^ x := hx.eq
  have tc : t ^^^ val c = (u ^^^ x) ^^^ y := by bv_decide
  let P : List Gate := [(u ^^^ x,y),(u,x)]
  have ok : containsAll (0 :: stage F) P := by
    refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ sy),
      List.mem_cons_of_mem _ j,List.mem_cons_of_mem _ sx,trivial⟩
  refine ⟨⟨P,ok,List.mem_cons.mpr (.inl tc),rfl⟩,?_⟩
  clear ok P
  intro P ok has
  obtain ⟨i,o,bad⟩ := bitOff (M:=M) d.same.1 (by unfold exterior;bv_decide)
  let f := shearAt i (val c)
  let D := P.map val ++ (0:Mask) :: stage F
  have fix (v) (h : v &&& M = v) : f v = v := shearFixed bad h _
  have kill : f (val c) = 0 := by
    have v : (exterior M (val c)).getLsbD i := d.same.2.2.symm ▸ o
    simp [exterior,bad] at v
    unfold f;rw [shearAt,if_pos v];bv_decide
  obtain ⟨z,cl⟩ := chainPorts p q w e d
  have source (v) (h : port F B v) : f v ∈ D := by
    by_cases n : v &&& M = v
    · have m : v ∈ 0 :: stage F := by
        apply Classical.byContradiction;intro ul
        obtain ⟨g,o,rfl,u⟩ := sharedSource p B v h.1 h.2 ul
        have s : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨o,u⟩
        have ext : exterior M (val g) = t := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at s
          rcases s with rfl|rfl|rfl
          · exact d.same.2.2
          · exact d.same.2.1
          rfl
        exact d.same.1 (ext.symm.trans (by unfold exterior;rw [n];bv_decide))
      rw [fix v n];exact List.mem_append.mpr (.inr m)
    rcases cl v h n with l|l
    · rw [l,kill];exact List.mem_append.mpr (.inr List.mem_cons_self)
    rw [l];unfold f;rw [shearAt,if_pos o]
    exact has
  have goal (v) (h : target B v) (m : v ∈ free F B) : v ∈ D := by
    by_cases n : v ∈ 0 :: stage F
    · exact List.mem_append.mpr (.inr n)
    obtain ⟨g,o,rfl,u⟩ := acrossGoal p.valid h m n
    have s : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨o,u⟩
    have ext : exterior M (val g) = t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at s
      rcases s with rfl|rfl|rfl
      · exact d.same.2.2
      · exact d.same.2.1
      rfl
    exact (d.same.1 (ext.symm.trans (by unfold exterior;rw [w.outputs _ h];bv_decide))).elim
  have l := payList p q (by simp [bridges,e]) f (shearAdd _ _) (fun _ h => fix _ (w.outputs _ h)) P ok source goal
  obtain ⟨g,m,v⟩ := z.2
  have ds : ((remnant F B).filter (liveImage D f)).length < (remnant F B).length := by
    refine List.length_filter_lt_length_iff_exists.mpr ⟨g,m,fun h => ?_⟩
    obtain ⟨u,vv,_⟩ := of_decide_eq_true h
    rcases v with v|v
    · exact u (by rw [←v];exact kill)
    exact vv (by rw [←v];exact kill)
  change (remnant F B).length < ((remnant F B).filter (liveImage D f)).length + P.length at l
  omega

theorem decodedTriple (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c) :
    ∃ u ∈ stage F, ∃ x ∈ stage F, ∃ y ∈ stage F,
      u ^^^ x ^^^ y = val c &&& M ∧
      (∀ v ∈ 0 :: stage F, ∀ z ∈ 0 :: stage F, v ^^^ z ≠ u ^^^ x ^^^ y) ∧
      u ^^^ x ∉ 0 :: stage F ∧ u ^^^ y ∉ 0 :: stage F ∧ x ^^^ y ∉ 0 :: stage F := by
  obtain ⟨u,j,t,k,eq,mu,_,mt,_⟩ := d.mix
  obtain ⟨x,sx,hx,_⟩ := d.next
  obtain ⟨y,sy,hy,_⟩ := d.link
  have au : exterior M (val a) ^^^ val a = u := by unfold exterior;rw [eq.eq];bv_decide
  have cb : val c = val b ^^^ y := hy.eq
  have ba : val b = val a ^^^ x := hx.eq
  have tc : exterior M (val a) ^^^ val c = (u ^^^ x) ^^^ y := by bv_decide
  have z : ∀ v ∈ 0 :: stage F, ∀ z ∈ 0 :: stage F, v ^^^ z ≠ u ^^^ x ^^^ y := by
    intro s f z m o
    have h := (decodedCost p q w e d).2 [(s,z)] ⟨f,m,trivial⟩ (List.mem_cons.mpr (.inl (tc.trans o.symm)))
    exact Nat.not_succ_le_self 1 h
  refine ⟨u,j,x,sx,y,sy,?_,z,?_,?_,?_⟩
  · rw [←tc,←d.same.2.2];unfold exterior;bv_decide
  · intro m;exact z _ m _ (List.mem_cons_of_mem _ sy) rfl
  · intro m;exact z _ m _ (List.mem_cons_of_mem _ sx) (by bv_decide)
  intro m;exact z _ m _ (List.mem_cons_of_mem _ j) (by bv_decide)
#print axioms decodedTriple
end
end MC.Cut.Strip.Fold.Triad.Core
