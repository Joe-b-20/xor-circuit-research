import DualRead
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
variable {gs : List Gate} {t : Bool} {U W : Word} {g : Gate}
variable {x y z h e d : Mask} {A B C : Word} {tag : Gate → Mask}

/-- A boundary triple in the two equations at a represented contact. -/
structure Arm (t : Bool) (gs : List Gate) (h e : Mask) (A : Word) (P : List Gate) : Prop where
  subset : P ⊆ gs
  unique : P.Nodup
  len : P.length = 2
  even : ∀ g ∈ P, ∀ z ∈ eqn g, oddMask z = false → z = e
  mem : ∀ g ∈ P, e ∈ eqn g
  privateGate : ∃ g ∈ P, h ∈ eqn g
  only : ∀ g ∈ P, ∀ x ∈ helpers t gs, x ∈ eqn g → x = h
  response : ∀ g ∈ gs, ∀ f, Pulse gs g f →
    ∀ r, (∀ x ∈ core t, read t r x = f x) →
    signal t A r = (f h ^^ P.contains g)

theorem build (m : h ∈ helpers t gs) (w : Witness3 t gs h e A) :
    ∃ P, Arm t gs h e A P := by
  obtain ⟨a,ma,b,mb,c,mc,p,rfl,g,i,j,k,v,u⟩ := w
  obtain ⟨out,o⟩ := helperOk m
  have l := boundary_odd t a ma
  have n := boundary_odd t b mb
  have q := boundary_odd t c mc
  have ee : oddMask (b ^^^ c) = false := by rw [odd_additive _ _,n,q];rfl
  have ne : g ≠ j := by
    rintro rfl
    have mem := u.mem_iff.mp (v.mem_iff.mpr (by simp : h ∈ [h,a,b ^^^ c]))
    rcases List.mem_cons.mp mem with rfl|mem
    · exact out mb
    rcases List.mem_cons.mp mem with rfl|mem
    · exact out mc
    rw [List.mem_singleton.mp mem,ee] at o;contradiction
  refine ⟨[g,j],by simp [i,k],by simp [ne],rfl,?_,?_,?_,?_,?_⟩
  · intro G I z J O
    simp only [List.mem_cons,List.not_mem_nil,or_false] at I
    rcases I with rfl|rfl
    · have t := v.mem_iff.mp J
      simp only [List.mem_cons,List.not_mem_nil,or_false] at t
      rcases t with rfl|rfl|rfl <;> first | rfl | simp_all only [Bool.true_eq_false]
    have t := u.mem_iff.mp J
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl <;> first | rfl | simp_all only [Bool.true_eq_false]
  · intro G I
    simp only [List.mem_cons,List.not_mem_nil,or_false] at I
    rcases I with rfl|rfl
    · exact v.mem_iff.mpr (by simp)
    exact u.mem_iff.mpr (by simp)
  · exact ⟨g,by simp,v.mem_iff.mpr (by simp)⟩
  · intro G I x H X
    obtain ⟨no,od⟩ := helperOk H
    have r : x ≠ b ^^^ c := fun y => Bool.false_ne_true (ee.symm.trans (y ▸ od))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at I
    rcases I with rfl|rfl
    · have z := v.mem_iff.mp X
      simp only [List.mem_cons,List.not_mem_nil,or_false] at z
      exact z.resolve_right (fun s => s.elim (fun e => no (e.symm ▸ ma)) r)
    have z := u.mem_iff.mp X
    simp only [List.mem_cons,List.not_mem_nil,or_false] at z
    exact False.elim (z.elim (fun e => no (e.symm ▸ mb))
      (fun s => s.elim (fun e => no (e.symm ▸ mc)) r))
  intro G _ f F r agr
  have s := F.2 _ i
  have t1 := F.2 _ k
  rw [parity_perm v] at s
  rw [parity_perm u] at t1
  rw [signal,parity_perm p]
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false,agr _ ma,agr _ mb,agr _ mc] at s t1 ⊢
  have E : [g,j].contains G = ((g == G) ^^ (j == G)) := by
    by_cases a : g = G
    · subst G;simp [beq_eq_false_iff_ne.mpr ne.symm]
    by_cases b : j = G
    · subst G;simp [beq_eq_false_iff_ne.mpr ne]
    simp [beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,Ne.symm a,Ne.symm b]
  rw [E,← s,← t1]
  bv_decide

variable {P Q R : List Gate}

theorem disjoint (a : Arm t gs h e A P) (b : Arm t gs h d B Q) (o : oddMask e = false)
    (ne : e ≠ d) : ∀ i ∈ P, ∀ j ∈ Q, i ≠ j := by
  intro i m j n k
  subst j
  exact ne (b.even i n e (a.mem i m) o)

/-- The number of recorded tags matching a test equals the number of selected gates. -/
theorem exactFilter (fr : Fresh gs) (nd : P.Nodup) (s : P ⊆ gs) (p : U = gs.map tag)
    {D : Test} (v : ∀ g ∈ gs, D (tag g) = P.contains g) :
    (U.filter D).length = P.length := by
  subst U
  rw [List.filter_map,List.length_map]
  let L := gs.filter (D ∘ tag)
  have dn : L.Nodup := (gatesND fr).filter _
  have eq : ∀ g, g ∈ L ↔ g ∈ P := by
    intro g
    simp only [L,List.mem_filter,Function.comp_apply]
    constructor
    · rintro ⟨m,a⟩
      rw [v g m] at a;exact List.contains_iff_mem.mp a
    intro m
    exact ⟨s m,(v g (s m)).trans (List.contains_iff_mem.mpr m)⟩
  exact Nat.le_antisymm (subLen dn (fun g m => (eq g).mp m)) (subLen nd (fun g m => (eq g).mpr m))

def test2 (t : Bool) (A B : Word) (z : Mask) := signal t A z ^^ signal t B z
def test3 (t : Bool) (A B C : Word) (z : Mask) := test2 t A B z && test2 t A C z

theorem four (fr : Fresh gs) (p : U = gs.map tag) (v : Reads t gs tag)
    (a : Arm t gs h e A P) (b : Arm t gs h d B Q) (o : oddMask e = false) (ne : e ≠ d) :
    (U.filter (test2 t A B)).length = 4 := by
  have sep := disjoint a b o ne
  have nd := List.nodup_append.mpr ⟨a.unique,b.unique,sep⟩
  have k : (P ++ Q).length = 4 := by rw [List.length_append,a.len,b.len]
  rw [← k];apply exactFilter fr nd (List.append_subset.mpr ⟨a.subset,b.subset⟩) p
  intro g i
  obtain ⟨f,F,agr⟩ := v g i
  rw [test2,a.response g i f F _ agr,b.response g i f F _ agr,List.contains_append]
  have no : ¬(P.contains g = true ∧ Q.contains g = true) :=
    fun u => sep _ (List.contains_iff_mem.mp u.1) _ (List.contains_iff_mem.mp u.2) rfl
  revert no;cases P.contains g <;> cases Q.contains g <;> simp

theorem singled (fr : Fresh gs) (p : U = gs.map tag) (v : Reads t gs tag)
    (a : Arm t gs h e A P) (b : Arm t gs h x B Q) (c : Arm t gs h y C R)
    (o : oddMask e = false) (r : oddMask x = false) (ab : e ≠ x) (ac : e ≠ y) (bc : x ≠ y) :
    (U.filter (test3 t A B C)).length = 2 := by
  rw [← a.len];apply exactFilter fr a.unique a.subset p
  intro g i
  obtain ⟨f,F,agr⟩ := v g i
  rw [test3,test2,test2,a.response g i f F _ agr,b.response g i f F _ agr,c.response g i f F _ agr]
  have no {P Q : List Gate} (s : ∀ i ∈ P, ∀ j ∈ Q, i ≠ j) :
      ¬(P.contains g = true ∧ Q.contains g = true) :=
    fun u => s _ (List.contains_iff_mem.mp u.1) _ (List.contains_iff_mem.mp u.2) rfl
  have u := no (disjoint a b o ab)
  have w := no (disjoint a c o ac)
  have z := no (disjoint b c r bc)
  revert u w z;cases P.contains g <;> cases Q.contains g <;> cases R.contains g <;> simp
#print axioms MC.Dual.singled
end MC.Dual
