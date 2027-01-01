import DualTests
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
variable {t : Bool} {F T : List Gate} {U : Word} {h k z : Mask} {A B C D : Word}
variable {tag : Gate → Mask} {g j : Gate}

def meet (t : Bool) (A B C D : Word) (z : Mask) := test2 t A B z && test2 t C D z

theorem shared (a : Active t F h A B) (b : Active t F k C D) (n : h ≠ k)
    (s : Reads t F tag) (i : g ∈ F) (w : meet t A B C D (tag g)) :
    h ∉ eqn g ∧ ∃ y, Touch F (core t) h y ∧ Touch F (core t) k y ∧
      y ∈ eqn g ∧ oddMask y = false := by
  obtain ⟨x,m⟩ := Bool.and_eq_true_iff.mp w
  obtain ⟨_,y,p,r,c,f⟩ := a.hit s i x
  obtain ⟨no,u,q,v,d,_⟩ := b.hit s i m
  have l := f _ v d
  subst u
  exact ⟨fun t => n (no h a.mem t),y,p,q,r,c⟩

theorem oneGate (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (n : h ≠ k) (s : Reads t F tag)
    (i : g ∈ F) (w : meet t A B C D (tag g)) (u : j ∈ F) (v : meet t A B C D (tag j)) :
    g = j := by
  obtain ⟨ng,y,lh,lk,r,c⟩ := shared a b n s i w
  obtain ⟨nj,x,rh,rk,m,d⟩ := shared a b n s u v
  obtain ⟨out,o⟩ := helperOk a.mem
  have eq := oneCommon p.ok.1 p.fr out (helperOk b.mem).1 n o lh rh lk rk
  obtain ⟨e,f,P,Q,ne,l,t⟩ := a.real
  have X := (fires s l t ne i).mp (Bool.and_eq_true_iff.mp w).1
  have Y := (fires s l t ne u).mp (Bool.and_eq_true_iff.mp v).1
  rcases X with x1|x1 <;> rcases Y with y1|y1
  · exact l.uniqueOutside x1 y1 ng nj
  · exact False.elim (ne ((l.even _ x1 _ r c).symm.trans (eq.trans (t.even _ y1 _ m d))))
  · exact False.elim (ne ((l.even _ y1 _ m d).symm.trans (eq.symm.trans (t.even _ x1 _ r c))))
  · exact t.uniqueOutside x1 y1 ng nj

/-- Two distinct repeated helpers can share at most one unit of response weight. -/
theorem overlap (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (n : h ≠ k) : mass (!t) T (meet t A B C D) ≤ 1 := by
  obtain ⟨tag,r,s⟩ := realize p.ok p.fr p.recd
  rw [p.bill,r,List.filter_map,List.length_map]
  have nd := (gatesND p.fr).filter (meet t A B C D ∘ tag)
  have eq (g) (i : g ∈ F.filter (meet t A B C D ∘ tag))
      (j) (u : j ∈ F.filter (meet t A B C D ∘ tag)) : g = j :=
    oneGate p a b n s (List.mem_filter.mp i).1 (List.mem_filter.mp i).2
      (List.mem_filter.mp u).1 (List.mem_filter.mp u).2
  generalize F.filter (meet t A B C D ∘ tag) = L at nd eq ⊢
  match L with
  | [] | [_] => simp
  | g::j::L =>
    have x := eq g (by simp) j (by simp)
    exact False.elim ((List.nodup_cons.mp nd).1 (by simp [x]))

theorem overlapLabel (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (n : h ≠ k) (m : 0 < mass (!t) T (meet t A B C D)) :
    h ^^^ k ∈ pairs (core t) := by
  obtain ⟨tag,r,s⟩ := realize p.ok p.fr p.recd
  rw [p.bill,r,List.filter_map,List.length_map] at m
  obtain ⟨g,i⟩ := List.exists_mem_of_length_pos m
  obtain ⟨_,y,⟨x,mx,_,_,v⟩,⟨z,mz,_,_,w⟩,_⟩ := shared a b n s
    (List.mem_filter.mp i).1 (List.mem_filter.mp i).2
  have l : h ^^^ k = x ^^^ z := by rw [eqn_xor v,eqn_xor w];bv_decide
  rw [l];exact in_pairs mx mz

theorem sharedDegree (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (n : h ≠ k) (v : z ∈ helpers (!t) T) (w : meet t A B C D z) :
    degreeAt T z = 3 := by
  have l := List.count_pos_iff.mpr (p.used v)
  have u := Nat.le_trans (cap p w) (overlap p a b n)
  rw [p.count] at l
  rw [weight,if_neg (helperOk v).1] at l u
  omega
#print axioms MC.Dual.overlap
#print axioms MC.Dual.overlapLabel
end MC.Dual
