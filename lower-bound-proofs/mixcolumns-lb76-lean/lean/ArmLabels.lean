import ArmFrontier
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U A B : Word} {h k x : Mask}

def labelSet (L : Packet) := L.flatMap fun w => (pairs w).filter fun e => e != 0
def catalog (t : Bool) := (candidates t).map fun r => (indexOf t r.2, r.2.length, labelSet r.2)
def earlier (t : Bool) (i j n : Nat) (x : Mask) :=
  (nextSite t i == j && n == 2 && (pairs (four i)).contains x)
def options (t : Bool) (i j m n : Nat) (x : Mask) :=
  i == j || earlier t i j n x || earlier t j i m x

def apartCheck (t : Bool) :=
  let L := catalog t
  L.all fun p => (sites t).contains p.1 && L.all fun q =>
    p.2.2.all fun e => !(q.2.2.contains e) || options t p.1 q.1 p.2.1 q.2.1 e

theorem apartOK (t : Bool) : apartCheck t := by cases t <;> native_decide

theorem recordOf (p : Duality t F T U) (a : Active t F h A B) :
    (site t h,(bucket t h).length,labelSet (bucket t h)) ∈ catalog t := by
  have n : A ≠ B := by
    intro e
    subst B
    have y := a.bill p
    have z : test2 t A A = fun _ => false := by funext x;simp [test2]
    rw [p.bill,z,List.filter_eq_nil_iff.mpr (by simp)] at y
    contradiction
  have m : 2 ≤ (bucket t h).length :=
    subLen (xs:=[A,B]) (by simp [n]) (by simp [a.first,a.last])
  have r : (h,bucket t h) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true m⟩
    unfold bucket at *
    cases e : (table (core t))[h]? with
    | none => simp [e] at m
    | some w => rfl
  exact List.mem_map.mpr ⟨_,r,by rw [index_eq];rfl⟩

theorem marked (a : Active t F h A B)
    (r : Represents F (core t) x) (s : Touch F (core t) h x) : x ∈ labelSet (bucket t h) := by
  obtain ⟨w,m,_,_,b,_,c,_,v,rfl,_⟩ := witness3 (helperOk a.mem).1 r s
  have nz : b ^^^ c ≠ 0#32 := by
    obtain ⟨z,mz,_,_,f⟩ := s
    have eq := eqn_xor f
    intro e
    rw [e,BitVec.xor_zero] at eq
    exact (helperOk a.mem).1 (eq.symm ▸ mz)
  exact List.mem_flatMap.mpr ⟨w,m,List.mem_filter.mpr
    ⟨in_pairs (v.mem_iff.mpr (by simp)) (v.mem_iff.mpr (by simp)),bne_iff_ne.mpr nz⟩⟩

theorem allowed {C D : Word} (p : Duality t F T U) (a : Active t F h A B)
    (b : Active t F k C D) (r : Represents F (core t) x)
    (i : Touch F (core t) h x) (j : Touch F (core t) k x) :
    options t (site t h) (site t k) (bucket t h).length (bucket t k).length x := by
  have f := List.all_eq_true.mp (apartOK t) _ (recordOf p a)
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp f).2 _ (recordOf p b)
  have u := List.all_eq_true.mp g x (marked a r i)
  apply (Bool.or_eq_true_iff.mp u).resolve_left
  have v : (labelSet (bucket t k)).contains x = true := List.contains_iff_mem.mpr (marked b r j)
  change (!((labelSet (bucket t k)).contains x)) ≠ true
  rw [v];decide
#print axioms MC.Demand.allowed
end MC.Demand
