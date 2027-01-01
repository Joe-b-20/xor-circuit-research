import BridgePatch
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 3600000
variable {gs : List Gate} {A B C : Word} {p : Mask × Mask}

def box (A B : Word) := ordered A B ++ ordered B A
def Off (gs : List Gate) (A B : Word) :=
  ∀ x ∈ A, ∀ y ∈ B, ¬ (x = y ∨ Five.Link true gs x y)

theorem boxMem (a : A.Nodup) (c : B.Nodup) (m : p ∈ box A B) :
    (p.1 ∈ A ∧ p.2 ∈ B) ∨ (p.1 ∈ B ∧ p.2 ∈ A) := by
  rcases List.mem_append.mp m with r|r
  · obtain ⟨i,j,_⟩ := (orderMem c).mp r;exact .inl ⟨i,j⟩
  obtain ⟨i,j,_⟩ := (orderMem a).mp r;exact .inr ⟨i,j⟩

theorem boxND (a : A.Nodup) (c : B.Nodup) (o : Off gs A B) : (box A B).Nodup := by
  refine List.nodup_append.mpr ⟨orderND a c,orderND c a,?_⟩
  intro p i q j eq
  subst q
  exact o _ ((orderMem c).mp i).1 _ ((orderMem a).mp j).1 (.inl rfl)

theorem orderedOff (o : ∀ x ∈ A, x ∉ B) : (ordered A B).length = A.length * B.length := by
  induction A with
  | nil => simp [ordered]
  | cons x A ih =>
    rw [show ordered (x::A) B = ((B.erase x).map fun y => (x,y)) ++ ordered A B by
          simp [ordered],List.length_append,List.length_map,List.erase_of_not_mem (o x List.mem_cons_self),
        ih (fun y i => o y (List.mem_cons_of_mem _ i)),List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem boxSize (o : Off gs A B) : (box A B).length = 2*(A.length*B.length) := by
  rw [box,List.length_append,orderedOff (fun _ i j => o _ i _ j (.inl rfl)),
    orderedOff (fun _ i j => o _ j _ i (.inl rfl)),Nat.mul_comm B.length];omega

theorem boxSub (fr : Fresh gs) (a : A.Nodup) (c : B.Nodup)
    (s : A ⊆ absent true gs) (t : B ⊆ absent true gs) (o : Off gs A B) :
    box A B ⊆ gaps gs := by
  intro p m
  apply (Dense.holeMem (aND fr)).mpr
  rcases boxMem a c m with ⟨i,j⟩|⟨i,j⟩
  · exact ⟨s i,t j,fun e => o _ i _ j (.inl e),fun v => o _ i _ j (.inr v)⟩
  exact ⟨t i,s j,fun e => o _ j _ i (.inl e.symm),fun v => o _ j _ i (.inr v.sym)⟩

theorem threeBoxes (fr : Fresh gs) (a : A.Nodup) (c : B.Nodup) (d : C.Nodup)
    (s : A ⊆ absent true gs) (t : B ⊆ absent true gs) (u : C ⊆ absent true gs)
    (v : Off gs A B) (w : Off gs A C) (z : Off gs B C) :
    2*(A.length*B.length + A.length*C.length + B.length*C.length) ≤ (gaps gs).length := by
  have k : Off gs A (B ++ C) :=
    fun x i y j => (List.mem_append.mp j).elim (v x i y) (w x i y)
  have n : (B ++ C).Nodup := List.nodup_append.mpr ⟨c,d,fun _ i _ j e => z _ i _ j (.inl e)⟩
  have sub : B ++ C ⊆ absent true gs := fun _ j => (List.mem_append.mp j).elim (@t _) (@u _)
  have nd : (box A (B ++ C) ++ box B C).Nodup := by
    refine List.nodup_append.mpr ⟨boxND a n k,boxND c d z,?_⟩
    intro p i q j eq
    subst q
    rcases boxMem a n i with ⟨m,_⟩|⟨_,m⟩ <;> rcases boxMem c d j with ⟨l,r⟩|⟨l,r⟩
    · exact v _ m _ l (.inl rfl)
    · exact w _ m _ l (.inl rfl)
    · exact w _ m _ r (.inl rfl)
    exact v _ m _ r (.inl rfl)
  have r := subLen (ys:=gaps gs) nd (fun _ m => (List.mem_append.mp m).elim
    (fun h => boxSub fr a n s sub k h) (fun h => boxSub fr c d t u z h))
  rw [List.length_append,boxSize k,boxSize z,List.length_append,Nat.mul_add] at r
  omega

theorem products {x y z : Nat} (a : 1 ≤ x) (c : 1 ≤ y) (d : 1 ≤ z)
    (i : 2 ≤ x ∨ 2 ≤ y) (j : 2 ≤ x ∨ 2 ≤ z) (k : 2 ≤ y ∨ 2 ≤ z) :
    8 ≤ x*y + x*z + y*z ∧ (2 ≤ x → 2 ≤ y → 2 ≤ z → 12 ≤ x*y + x*z + y*z) := by
  constructor
  · by_cases p : 2 ≤ x
    · rcases k with q|q
      · have := Nat.mul_le_mul p q;have := Nat.mul_le_mul p d;have := Nat.mul_le_mul q d;omega
      have := Nat.mul_le_mul p c;have := Nat.mul_le_mul p q;have := Nat.mul_le_mul c q;omega
    have q := i.resolve_left p
    have r := j.resolve_left p
    have := Nat.mul_le_mul a q;have := Nat.mul_le_mul a r;have := Nat.mul_le_mul q r;omega
  intro p q r
  have := Nat.mul_le_mul p q;have := Nat.mul_le_mul p r;have := Nat.mul_le_mul q r;omega

def Toll (gs : List Gate) :=
  16 ≤ (gaps gs).length ∧ ((far gs).length ≤ 1 → 24 ≤ (gaps gs).length)

theorem toll (ok : Run true gs) (fr : Fresh gs) (a : Ample gs) (d : (far gs).length ≤ 2)
    {h i j : Mask} (p : h ∈ shadow gs) (q : i ∈ shadow gs) (r : j ∈ shadow gs)
    (w : h ≠ i) (x : h ≠ j) (y : i ≠ j) (l : Apart gs h i) (m : Apart gs h j)
    (n : Apart gs i j) : Toll gs := by
  have k := threeBoxes fr (patchND fr h) (patchND fr i) (patchND fr j)
    (patchSub _ _) (patchSub _ _) (patchSub _ _) l m n
  have u := positive fr a p
  have v := positive fr a q
  have t := positive fr a r
  obtain ⟨b₁,b₂⟩ := products (by omega) (by omega) (by omega)
    (uniqueSmall ok fr a d p q w) (uniqueSmall ok fr a d p r x) (uniqueSmall ok fr a d q r y)
  refine ⟨by omega,?_⟩
  intro s
  have := b₂ (by omega) (by omega) (by omega)
  omega

theorem fewLabels (ok : Run true gs) (fr : Fresh gs) (a : Ample gs)
    (low : b gs + ((far gs).length : Int) < 3) : Toll gs := by
  have bp := Dense.paidCost true gs
  change _ ≤ b gs at bp
  obtain ⟨e,_,h,i,j,p,q,r,x,y,z⟩ := tripleNeeded ok low
  exact toll ok fr a (by omega) p.1 q.1 r.1 (fun t => x (congrArg _ t))
    (fun t => y (congrArg _ t)) (fun t => z (congrArg _ t))
    (separate p q x) (separate p r y) (separate q r z)
end
#print axioms MC.Bridge.fewLabels
end MC.Bridge
