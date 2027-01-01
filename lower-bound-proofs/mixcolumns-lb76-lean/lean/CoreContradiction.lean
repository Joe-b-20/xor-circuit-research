import CoreRemote
import CoreRadius
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Distance MC.Innovations
set_option maxHeartbeats 5700000
noncomputable section
open Classical
variable {gs : List Gate} {e x y z : Mask} {g : Gate} {L : Word} {f : Mask → Mask}

def projectGate (f : Mask → Mask) (g : Gate) := xx ((eqn g).map f)

theorem projectForm (p : (eqn g).Perm [x,y,z]) :
    projectGate f g = f x ^^^ (f y ^^^ f z) := by
  rw [projectGate,xx_perm (p.map f)];simp [xx]

theorem rankWith (ok : Run true gs) (same : ∀ x, oddMask x = true → f x = shade x)
    (pay : ∀ g ∈ gs, projectGate f g ∈ sums L) : 3 ≤ L.length := by
  have flow (G : List Gate) (s : G ⊆ gs) (w : wellFormed G) :
      ∀ x ∈ wires G, f x ∈ sums L := by
    induction G with
    | nil =>
      intro x i
      rw [same x (boundary_odd true x (List.mem_append.mpr (.inl i))),seen (i:=1) (atoms.1 x i) (by decide)];exact zero _
    | cons g G ih =>
      obtain ⟨⟨a,b⟩,k⟩ := wf_cons.mp w
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      specialize ih n k
      intro x i
      rcases List.mem_cons.mp i with rfl|i
      · have p := pay g m
        simp only [projectGate,eqn,xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
          BitVec.xor_zero] at p
        have r := add (ih _ b) (add (ih _ a) p)
        rwa [← BitVec.xor_assoc (f g.1) (f g.1),BitVec.xor_self,BitVec.zero_xor,
          ← BitVec.xor_assoc (f g.2) (f g.2),BitVec.xor_self,BitVec.zero_xor] at r
      exact ih _ i
  let V : Word := [32,96,128]
  have k : sums V ⊆ sums L := by
    apply included
    intro v m
    obtain ⟨x,i,a⟩ := atoms.2.2 _ m
    rw [← seen (i:=1) a (by decide)]
    rw [← same x (boundary_odd true x i)]
    exact flow gs (List.Subset.refl _) ok.1 x (ok.2 i)
  have h := subLen (show (sums V).Nodup by decide +kernel) k
  rw [sumsize,sumsize] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

structure Paint (e : Mask) (f : Mask → Mask) (L : Word) : Prop where
  onShort : ∀ x, Near x 4 → f x = shade x
  onOdd : ∀ x, oddMask x = true → f x = shade x
  plane : ∀ a, Shows e a 6 → f e ^^^ a ∈ sums L

theorem recolor (m : e ∈ far gs) : ∃ f L, L.length = 2 ∧ Paint e f L := by
  by_cases h : ∃ a, Shows e a 6
  · obtain ⟨a,p⟩ := h
    obtain ⟨L,k,r⟩ := SixBall.plane p
    refine ⟨fun x => if x = e then a else shade x,L,k,?_,?_,?_⟩
    · intro x u
      exact if_neg (fun (t : x = e) => (away m).2.1 (t ▸ u))
    · intro x u
      exact if_neg (fun t => by rw [t,(away m).1] at u;contradiction)
    intro b q
    rw [if_pos rfl,BitVec.xor_comm];exact r b q
  exact ⟨shade,[0,0],rfl,fun _ _ => rfl,fun _ _ => rfl,fun a v => (h ⟨a,v⟩).elim⟩

theorem shortOr (s : Outer gs) (m : e ∈ far gs) (w : x ∈ wires gs)
    (o : oddMask x = false) : Near x 4 ∨ x = e := by
  by_cases p : Near x 4
  · exact .inl p
  exact .inr (sameFar s (List.mem_filter.mpr
    ⟨Peak.unlisted w o (fun t => p (t.le (by decide))),by simp [p]⟩) m)

theorem repeatedEnd (p : Paint e f L) (t : (eqn g).Perm [e,e,x]) :
    projectGate f g ∈ sums L := by
  have a := eqn_xor t
  have k : x = 0 := by bv_decide
  have n := smallLaw nearZero nearZero nearZero (by decide) (by decide) (by decide)
    (by decide) (show (0:Mask) ^^^ 0 = 0 by decide)
  have z : shade 0 = 0 := by bv_decide
  rw [projectForm t,k,p.onShort _ (nearZero.le (by decide)),z,show f e ^^^ (f e ^^^ 0) = 0 by bv_decide];exact zero _

theorem paidLong (s : Outer gs) (m : e ∈ far gs) (p : Paint e f L) (mg : g ∈ gs)
    (t : (eqn g).Perm [e,x,y]) (a : oddMask x = false) (b : oddMask y = false) :
    projectGate f g ∈ sums L := by
  have inc := allWires s.c.ok.1 mg
  have i := inc (t.mem_iff.mpr (by simp : x ∈ [e,x,y]))
  have j := inc (t.mem_iff.mpr (by simp : y ∈ [e,x,y]))
  rcases shortOr s m i a with u|rfl
  · rcases shortOr s m j b with v|rfl
    · rw [projectForm t,p.onShort _ u,p.onShort _ v]
      exact p.plane _ (farEvens s m (eqn_xor t).symm i a j b u v)
    exact repeatedEnd p (t.trans (.cons _ (.swap _ _ _)))
  exact repeatedEnd p t

theorem payOdd (s : Outer gs) (m : e ∈ far gs) (p : Paint e f L) (mg : g ∈ gs)
    (t : (eqn g).Perm [x,y,z]) (a : oddMask x = true) (b : oddMask y = true) (c : oddMask z = false) :
    projectGate f g ∈ sums L := by
  have inc := allWires s.c.ok.1 mg
  have j := inc (t.mem_iff.mpr (by simp : z ∈ [x,y,z]))
  rcases shortOr s m j c with u|rfl
  · have q := localOdds s mg t a b c u
    rw [projectForm t,p.onOdd _ a,p.onOdd _ b,p.onShort _ u,← chargeForm t,q]
    exact zero _
  have r := t.trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  rw [projectForm r,p.onOdd _ a,p.onOdd _ b]
  exact p.plane _ (farOdds s m (eqn_xor r).symm (inc (t.mem_iff.mpr (by simp))) a
    (inc (t.mem_iff.mpr (by simp))) b)

theorem payAll (s : Outer gs) (m : e ∈ far gs) (p : Paint e f L) (g) (mg : g ∈ gs) :
    projectGate f g ∈ sums L := by
  have inc := allWires s.c.ok.1 mg
  have t : (eqn g).Perm [g.1,g.2,val g] := .refl _
  have o : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  cases a : oddMask g.1 <;> cases b : oddMask g.2 <;> rw [a,b] at o
  · rcases shortOr s m (inc (by simp [eqn])) a with x|u
    · rcases shortOr s m (inc (by simp [eqn])) b with y|v
      · rcases shortOr s m (inc (by simp [eqn] : val g ∈ eqn g)) o with z|w
        · have q := localEvens s mg t a b o x y z
          rw [projectForm t,p.onShort _ x,p.onShort _ y,p.onShort _ z,← chargeForm t,q]
          exact zero _
        exact paidLong s m p mg (by rw [← w];exact t.trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) a b
      exact paidLong s m p mg (by rw [← v];exact t.trans (.swap _ _ _)) a o
    exact paidLong s m p mg (by rw [← u];exact t) b o
  · exact payOdd s m p mg (t.trans ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))) b o a
  · exact payOdd s m p mg (t.trans (.cons _ (.swap _ _ _))) a o b
  exact payOdd s m p mg t a b o

/-- The top transpose count is impossible, independent of the forward count. -/
theorem noTop (c : Top gs) (l : Least gs.length) : False := by
  have s : Outer gs := ⟨c,l⟩
  obtain ⟨e,m⟩ := List.exists_mem_of_length_pos (show 0 < (far gs).length by rw [farOne s];decide)
  obtain ⟨f,L,n,p⟩ := recolor m
  have := rankWith c.ok p.onOdd (payAll s m p)
  omega
end
#print axioms MC.Island.noTop
end MC.Island
