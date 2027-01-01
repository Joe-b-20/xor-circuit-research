import PieceRefine
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {t : Bool} {S : Tests} {D : Test} {G : Program}

theorem identityZero (t : Bool) (a : Additive D) : xx (exposed t D) = 0 := by
  have c : (List.range 32).all fun i =>
      xx (((core t).filter fun x => x.getLsbD i).map (originKey t)) == 0 := by
    cases t <;> native_decide
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  have aux (R : Word) : (xx (support R D (originKey t))).getLsbD i =
      D (xx ((R.filter fun x => x.getLsbD i).map (originKey t))) := by
    induction R with
    | nil => simp [xx,support];exact nullTest a
    | cons x R ih =>
      have eq (y : Mask) (L : Word) : xx (y::L) = y ^^^ xx L := rfl
      unfold support at *
      rw [List.filter_cons,List.filter_cons]
      cases e : D (originKey t x) <;> cases b : x.getLsbD i <;>
        simp only [e,b,Bool.false_eq_true,if_true,if_false,List.map_cons,eq,
          BitVec.getLsbD_xor,a _ _,ih,Bool.false_xor]
  rw [exposed,aux,beq_iff_eq.mp (List.all_eq_true.mp c _ (List.mem_range.mpr h)),nullTest a];simp

theorem exposedND (t : Bool) (D : Test) : (exposed t D).Nodup := by
  have d : (core t).Nodup := by cases t <;> native_decide
  unfold exposed support;exact d.filter _

def parts (t : Bool) (S : Tests) := S.map (exposed t)

theorem occurrences (t : Bool) (S : Tests) (x : Mask) :
    (parts t S).flatten.count x =
      if x ∈ core t then markedAt S (originKey t x) else 0 := by
  induction S with
  | nil => simp [parts,markedAt]
  | cons f S ih =>
    rw [show parts t (f::S) = exposed t f :: parts t S by rfl,List.flatten_cons,
      List.count_append,(exposedND t f).count,ih,addMark]
    by_cases i : x ∈ core t <;> cases h : f (originKey t x) <;>
      simp [exposed,support,i,h]

theorem directFamily (ok : Run (!t) G) (v : Colors G D S) :
    Free t (parts t S) ∧ (parts t S).flatten.Perm (exposed t D) := by
  have r : (parts t S).flatten.Perm (exposed t D) := by
    apply List.perm_iff_count.mpr
    intro x
    rw [occurrences,(exposedND t D).count]
    by_cases i : x ∈ core t
    · have q : (core t).all fun y => (core (!t)).contains (originKey t y) := by
        cases t <;> native_decide
      have m := ok.2 (List.contains_iff_mem.mp (List.all_eq_true.mp q x i))
      rw [if_pos i,v.cover _ m]
      cases j : D (originKey t x) <;> simp [exposed,support,i,j]
    simp [exposed,support,i]
  refine ⟨⟨r.nodup_iff.mpr (exposedND t D),fun _ m =>
      (List.mem_filter.mp (r.mem_iff.mp m)).1,?_⟩,r⟩
  intro W m
  obtain ⟨f,i,rfl⟩ := List.mem_map.mp m
  obtain ⟨a,b⟩ := v.soundness f i
  exact ⟨identityZero _ a,exposedPos t a b⟩

/-- For every circuit, even with redundant gates, and every binary linear test. -/
theorem direct (ok : Run (!t) G) (a : Additive D) :
    ∃ S, Colors G D S ∧ Free t (parts t S) ∧
      (parts t S).flatten.Perm (exposed t D) ∧ S.length ≤ 8 ∧
      ((exposed t D).length < 64 → S.length ≤ 7) := by
  obtain ⟨S,v⟩ := refineTest ok.1 a
  obtain ⟨f,r⟩ := directFamily ok v
  have e := eight f
  have u := seven f
  rw [r.length_eq] at u
  unfold parts at e u
  rw [List.length_map] at e u
  exact ⟨S,v,f,r,e,u⟩

#print axioms MC.Pieces.identityZero
#print axioms MC.Pieces.direct
end MC.Pieces
