import ArmLabels
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2600000
set_option maxRecDepth 6600
variable {F T : List Gate} {t : Bool} {U A B C D : Word} {h k e z : Mask} {g : Gate}

private theorem representsOf (wf : wellFormed F) (m : g ∈ F)
    (zero : e ≠ 0#32) (o : oddMask e = false) (v : e ∈ eqn g)
    (single : ∀ y ∈ eqn g, oddMask y = false → y = e)
    (no : ∀ y ∈ helpers t F, y ∉ eqn g) :
    Represents F (core t) e := by
  have r : ∃ x y, (eqn g).Perm [x,y,e] := by
    simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl
    · exact ⟨g.2,val g,(List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))⟩
    · exact ⟨g.1,val g,.cons _ (.swap _ _ _)⟩
    · exact ⟨g.1,g.2,.refl _⟩
  obtain ⟨x,y,f⟩ := r
  have a : x ∈ eqn g := f.mem_iff.mpr (by simp)
  have b : y ∈ eqn g := f.mem_iff.mpr (by simp)
  have xor := eqn_xor f
  have same : oddMask x = oddMask y := by
    exact (congrArg oddMask xor).trans (by rw [odd_additive _ _,o,Bool.xor_false])
  have i : oddMask x = true := by
    cases c : oddMask x with
    | true => rfl
    | false =>
      have u := single _ a c
      have w := single _ b (same.symm.trans c)
      exact False.elim (zero (by rw [u,w,BitVec.xor_self] at xor;exact xor))
  have out (l) (q : l ∈ eqn g) (r : oddMask l = true) : l ∈ core t := by
    rcases List.mem_append.mp (allWires wf m q) with j|j
    · apply Classical.byContradiction
      intro n
      exact no _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨j,r⟩,by simp [n]⟩) q
    exact List.mem_append.mpr (.inl j)
  exact ⟨x,out _ a i,y,out _ b (same.symm.trans i),by rw [xor];bv_decide,g,m,f⟩

def Remote (t : Bool) (h k : Mask) : Prop :=
  site t h ≠ site t k ∧
  (nextSite t (site t h) ≠ site t k ∨ (bucket t k).length ≠ 2) ∧
  (nextSite t (site t k) ≠ site t h ∨ (bucket t h).length ≠ 2)

theorem commonLabel (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (n : h ≠ k) (r : z ∈ U) (u : test2 t A B z) (v : test2 t C D z) :
    ∃ y, Represents F (core t) y ∧ Touch F (core t) h y ∧ Touch F (core t) k y := by
  obtain ⟨tag,w,s⟩ := realize p.ok p.fr p.recd
  rw [w] at r
  obtain ⟨G,i,rfl⟩ := List.mem_map.mp r
  obtain ⟨no,y,lh,lk,m,o⟩ := Dual.shared a b n s i (Bool.and_eq_true_iff.mpr ⟨u,v⟩)
  obtain ⟨only,x,_,_,_,single⟩ := a.hit s i u
  have ex := single y m o
  subst x
  have nz : y ≠ 0#32 := by
    obtain ⟨l,ml,_,_,e⟩ := lh
    have d := eqn_xor e
    intro j
    rw [j,BitVec.xor_zero] at d
    exact (helperOk a.mem).1 (d.symm ▸ ml)
  have rep := representsOf (t:=t) p.ok.1 i nz o m single fun l j q => no ((only l j q) ▸ q)
  exact ⟨y,rep,lh,lk⟩

/-- Sharing across different sites requires a two-input label in the
earlier plane and exactly two descriptions at the later site. -/
theorem localTag (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (r : z ∈ U) (u : test2 t A B z) (v : test2 t C D z) :
    site t h = site t k ∨ ∃ y, Represents F (core t) y ∧ Touch F (core t) h y ∧
      Touch F (core t) k y ∧
      ((nextSite t (site t h) = site t k ∧ (bucket t k).length = 2 ∧ y ∈ pairs (four (site t h))) ∨
       (nextSite t (site t k) = site t h ∧ (bucket t h).length = 2 ∧ y ∈ pairs (four (site t k)))) := by
  by_cases n : h = k
  · exact .inl (congrArg (site t) n)
  obtain ⟨y,rep,lh,lk⟩ := commonLabel p a b n r u v
  have l := allowed p a b rep lh lk
  simp only [options,earlier,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.contains_iff_mem] at l
  rcases l with (l|⟨⟨i,j⟩,q⟩)|⟨⟨i,j⟩,q⟩
  · exact .inl l
  · exact .inr ⟨_,rep,lh,lk,.inl ⟨i,j,q⟩⟩
  · exact .inr ⟨_,rep,lh,lk,.inr ⟨i,j,q⟩⟩

theorem exclude (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (ne : Remote t h k) (r : z ∈ U) (u : test2 t A B z) (v : test2 t C D z) : False := by
  rcases localTag p a b r u v with eq|⟨_,_,_,_,j⟩
  · exact ne.1 eq
  rcases j with ⟨i,l,_⟩|⟨i,l,_⟩
  · exact ne.2.1.elim (fun m => m i) (fun m => m l)
  · exact ne.2.2.elim (fun m => m i) (fun m => m l)

theorem disjointTests (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (ne : Remote t h k) : mass (!t) T (meet t A B C D) = 0 := by
  rw [p.bill]
  have j : U.filter (meet t A B C D) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z r
    obtain ⟨i,m⟩ := List.mem_filter.mp r
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp m
    exact exclude p a b ne i u v
  rw [j];rfl

theorem distanceEight (p : Duality t F T U) (a : Active t F h A B) (b : Active t F k C D)
    (ne : Remote t h k) :
    mass (!t) T (Dual.diff (test2 t A B) (test2 t C D)) = 8 := by
  have w := splitMass p (test2 t A B) (test2 t C D)
  rw [a.bill p,b.bill p] at w
  change 4 + 4 = _ + 2*mass (!t) T (meet t A B C D) at w
  rw [disjointTests p a b ne] at w
  omega
#print axioms MC.Demand.distanceEight
end MC.Demand
