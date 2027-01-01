import DualMass
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {U : Word} {h k e d : Mask} {A B : Word}
variable {P Q : List Gate} {tag : Gate → Mask} {g : Gate}

/-- Two gate equations using the same represented even signal. -/
structure Contact (t : Bool) (F : List Gate) (h e : Mask) (A : Word) (P : List Gate) : Prop
    extends Arm t F h e A P where
  parityEven : oddMask e = false
  touch : Touch F (core t) h e

/-- The test uses two contacts actually present in this program. -/
structure Active (t : Bool) (F : List Gate) (h : Mask) (A B : Word) : Prop where
  mem : h ∈ helpers t F
  first : A ∈ bucket t h
  last : B ∈ bucket t h
  real : ∃ e d P Q, e ≠ d ∧ Contact t F h e A P ∧ Contact t F h d B Q

theorem select (p : Duality t F T U) (m : h ∈ helpers t F) (n : 2 ≤ rCount t F h) :
    ∃ A B, Active t F h A B := by
  have k : (repLinks t F h).Nodup := (listedND p.ok.1 p.fr _).filter _
  obtain ⟨e,d,s,j,ne⟩ : ∃ e d, e ∈ repLinks t F h ∧ d ∈ repLinks t F h ∧ e ≠ d := by
    unfold rCount at n
    generalize repLinks t F h = L at n k ⊢
    match L with
    | [] | [_] => simp at n
    | e::d::_ => exact ⟨e,d,by simp,by simp,by simp at k;exact k.1.1⟩
  have get (x) (i : x ∈ repLinks t F h) := witness3 (helperOk m).1
    (listedRep (linkMem.mp i).1) (linkMem.mp i).2
  obtain ⟨A,i,u⟩ := get e s
  obtain ⟨B,l,w⟩ := get d j
  obtain ⟨P,a⟩ := build m u
  obtain ⟨Q,b⟩ := build m w
  exact ⟨A,B,m,i,l,e,d,P,Q,ne,⟨a,listedEven (linkMem.mp s).1,(linkMem.mp s).2⟩,
    ⟨b,listedEven (linkMem.mp j).1,(linkMem.mp j).2⟩⟩

theorem Active.bill (p : Duality t F T U) (v : Active t F h A B) :
    mass (!t) T (test2 t A B) = 4 := by
  obtain ⟨e,d,P,Q,ne,a,b⟩ := v.real
  obtain ⟨tag,r,s⟩ := realize p.ok p.fr p.recd
  rw [p.bill,four p.fr r s a.toArm b.toArm a.parityEven ne]

theorem fires (s : Reads t F tag) (a : Contact t F h e A P) (b : Contact t F h d B Q)
    (ne : e ≠ d) (i : g ∈ F) : test2 t A B (tag g) = true ↔ g ∈ P ∨ g ∈ Q := by
  obtain ⟨f,r,v⟩ := s g i
  rw [test2,a.response _ i f r _ v,b.response _ i f r _ v]
  have no : ¬(P.contains g = true ∧ Q.contains g = true) :=
    fun w => disjoint a.toArm b.toArm a.parityEven ne _
      (List.contains_iff_mem.mp w.1) _ (List.contains_iff_mem.mp w.2) rfl
  rw [← List.contains_iff_mem,← List.contains_iff_mem (l:=Q)]
  revert no;cases P.contains g <;> cases Q.contains g <;> simp

theorem Active.hit (a : Active t F h A B) (s : Reads t F tag) (i : g ∈ F)
    (w : test2 t A B (tag g)) :
    (∀ x ∈ helpers t F, x ∈ eqn g → x = h) ∧
    ∃ y, Touch F (core t) h y ∧ y ∈ eqn g ∧ oddMask y = false ∧
      ∀ u ∈ eqn g, oddMask u = false → u = y := by
  obtain ⟨e,d,P,Q,ne,v,b⟩ := a.real
  rcases (fires s v b ne i).mp w with r|r
  · exact ⟨v.only _ r,e,v.touch,v.mem _ r,v.parityEven,v.even _ r⟩
  · exact ⟨b.only _ r,d,b.touch,b.mem _ r,b.parityEven,b.even _ r⟩

theorem Contact.uniqueOutside (a : Contact t F h e A P) {g j : Gate}
    (i : g ∈ P) (u : j ∈ P) (f : h ∉ eqn g) (v : h ∉ eqn j) : g = j := by
  obtain ⟨p,m,y⟩ := a.privateGate
  have ng : g ≠ p := fun eq => f (eq.symm ▸ y)
  have nj : j ≠ p := fun eq => v (eq.symm ▸ y)
  apply Classical.byContradiction
  intro ne
  have nd : [g,j,p].Nodup := by simp [ng,nj,ne]
  have r := subLen (ys:=P) nd (by simp [i,u,m])
  rw [a.len] at r
  exact (by decide : ¬ 3 ≤ 2) r
end MC.Dual
