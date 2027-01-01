import DualOverlap
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {U : Word} {h k z : Mask} {A B : Word} {D : Test}

def Alone (t : Bool) (F : List Gate) (h : Mask) (A B : Word) (z : Mask) : Prop :=
  test2 t A B z = true ∧ ∀ k C E, Active t F k C E → test2 t C E z = true → k = h

/-- Two units remain private to this helper even when every realized
pair test of every other helper is considered at the same time. -/
theorem exclusiveMass (p : Duality t F T U) (a : Active t F h A B)
    (cover : ∀ x, Alone t F h A B x → D x = true) : 2 ≤ mass (!t) T D := by
  obtain ⟨tag,r,s⟩ := realize p.ok p.fr p.recd
  obtain ⟨e,d,P,Q,ne,v,b⟩ := a.real
  obtain ⟨g,i,x⟩ := v.privateGate
  obtain ⟨j,m,y⟩ := b.privateGate
  have u := disjoint v.toArm b.toArm v.parityEven ne g i j m
  have nd : [g,j].Nodup := by simp [u]
  have use (G) (mem : G ∈ F) (own : h ∈ eqn G) (idx : G ∈ P ∨ G ∈ Q) : D (tag G) = true := by
    refine cover _ ⟨(fires s v b ne mem).mpr idx,?_⟩
    intro k C E t1 r1
    exact ((t1.hit s mem r1).1 h a.mem own).symm
  rw [p.bill,r,List.filter_map,List.length_map]
  have left : g ∈ F.filter (D ∘ tag) := List.mem_filter.mpr
    ⟨v.subset i,use _ (v.subset i) x (.inl i)⟩
  have right : j ∈ F.filter (D ∘ tag) := List.mem_filter.mpr
    ⟨b.subset m,use _ (b.subset m) y (.inr m)⟩
  exact subLen nd (by simp only [List.mem_cons,List.not_mem_nil,or_false]
                      intro q i;rcases i with rfl|rfl <;> assumption)

theorem partitionMass (p : Duality t F T U) (D E : Test) :
    mass (!t) T D = mass (!t) T (fun z => D z && E z) +
      mass (!t) T (fun z => D z && !E z) := by
  rw [p.bill,p.bill,p.bill]
  clear p
  induction U with
  | nil => rfl
  | cons x U ih =>
    cases a : D x <;> cases b : E x <;> simp only [List.filter_cons,a,b,Bool.and_true,
      Bool.false_and,Bool.not_true,Bool.not_false,Bool.true_and,if_true,if_false,
      Bool.false_eq_true,List.length_cons] <;> omega

abbrev Choice3 := Mask × Word × Word
def check (t : Bool) (w : Choice3) := test2 t w.2.1 w.2.2
def Valid (t : Bool) (F : List Gate) (w : Choice3) := Active t F w.1 w.2.1 w.2.2
def AloneAt (t : Bool) (F : List Gate) (w : Choice3) := Alone t F w.1 w.2.1 w.2.2

theorem other {w u : Choice3} (a : AloneAt t F w z) (b : Valid t F u)
    (n : u.1 ≠ w.1) : check t u z = false :=
  Bool.eq_false_iff.mpr fun m => n (a.2 _ _ _ b m)

theorem batch (p : Duality t F T U) (L : List Choice3) (nd : (L.map Prod.fst).Nodup)
    (ok : ∀ w ∈ L, Valid t F w) (cover : ∀ w ∈ L, ∀ z, AloneAt t F w z → D z = true) :
    2 * L.length ≤ mass (!t) T D := by
  induction L generalizing D with
  | nil => simp
  | cons w L ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    have b := ok w (by simp)
    have a := exclusiveMass p b (D:=fun z => D z && check t w z)
      (fun x u => Bool.and_eq_true_iff.mpr ⟨cover _ (by simp) _ u,u.1⟩)
    have l := ih d (fun g i => ok g (List.mem_cons_of_mem _ i)) (D:=fun z => D z && !check t w z)
      (by
        intro g i x m
        have ne : w.1 ≠ g.1 := fun eq => n (List.mem_map.mpr ⟨g,i,eq.symm⟩)
        change (D x && !check t w x) = true
        rw [other m b ne,cover g (List.mem_cons_of_mem _ i) x m];rfl)
    rw [partitionMass p D (check t w),List.length_cons]
    omega
#print axioms MC.Dual.exclusiveMass
#print axioms MC.Dual.batch
end MC.Dual
