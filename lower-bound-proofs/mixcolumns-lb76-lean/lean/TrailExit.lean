import TrailCancel
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask}

def ExitAt (F : List Gate) (r : Nat) (T : Mask) (a : Spot) :=
  a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ block a.1 = r ∧
  rest a.1 a.2.1 = T ∧ rest a.1 a.2.2 = T ∧ rest a.1 (val a.2) = 0 ∧
  (∀ t, T.getLsbD t → collide F r t = [a]) ∧
  (∀ t b, b ∈ collide F r t → b = a)

theorem singleExit (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (n : ¬Forked F r) : ∃ a, ExitAt F r T a := by
  have one (t) (u : T.getLsbD t) : (collide F r t).length = 1 := by
    have := conservation p n t
    have := twoImports p q u
    omega
  obtain ⟨t,u⟩ := bitOf q.nz
  obtain ⟨a,b⟩ := List.exists_mem_of_length_pos (show 0 < (collide F r t).length by rw [one t u];decide)
  obtain ⟨m,y,z,_⟩ := localMem.mp (List.mem_filter.mp b).1
  obtain ⟨l,d⟩ := collideRest p q b
  have unique (j) (w : T.getLsbD j) : collide F r j = [a] := by
    have v := coincide p q b w
    have e := one j w
    generalize collide F r j = L at e v ⊢
    cases L with
    | nil => contradiction
    | cons g L =>
      have k : L = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_cons] at e;omega)
      rw [k] at v ⊢;rw [List.mem_singleton.mp v]
  refine ⟨a,m,y,z,l,d,?_,unique,?_⟩
  · simp [val,restXor,l,d]
  intro v g o
  have e := coincide p q o u
  rw [unique t u] at e
  exact List.mem_singleton.mp e

inductive Track (F : List Gate) (t : Nat) (d : Spot) : Spot → Prop
  | stop {a} : Mark F t a → Sends F t a d → Track F t d a
  | step {a b} : Mark F t a → Sends F t a b → Track F t d b → Track F t d a

theorem laterChild (p : Valid F) (z : F = A ++ h::G) (m : g ∈ F) (e : Child h g) : g ∈ A := by
  have w : wellFormed (h::G) := tailWF (A:=A) (by rw [←z];exact p.ok.1)
  have f : Fresh (h::G) := by
    have y := p.fr
    rw [z] at y
    suffices ∀ A B : List Gate, Fresh (A ++ B) → Fresh B from this _ _ y
    intro A B
    induction A with
    | nil => exact id
    | cons k A ih => exact fun t => ih t.2
  have u := m;rw [z] at u
  rcases List.mem_append.mp u with l|l
  · exact l
  rcases List.mem_cons.mp l with rfl|l
  · exact (irreflexive p m e).elim
  apply False.elim;apply f.1
  apply allWires (wf_cons.mp w).2 l
  rcases e with l|l <;> simp [eqn,l]

theorem continueBit (m : Mark F t a) (z : Sends F t a b) :
    Mark F t b ∨ b ∈ collide F (block a.1) t := by
  have reg := inRegion z
  obtain ⟨y,u,d,c,_⟩ := z
  by_cases v : (val b.2).getLsbD t
  · exact .inl ⟨y,u,d,v⟩
  right
  refine List.mem_filter.mpr ⟨localMem.mpr ⟨y,u,reg,d⟩,?_⟩
  have q := m.2.2.2
  have l : b.2.1.getLsbD t ∨ b.2.2.getLsbD t := by
    rcases c with e|e
    · exact .inl (e ▸ q)
    exact .inr (e ▸ q)
  rw [val,BitVec.getLsbD_xor] at v
  cases x : b.2.1.getLsbD t <;> cases z : b.2.2.getLsbD t <;> simp [x,z] at v l ⊢

theorem runsToExit (p : Valid F) (z : ExitAt F r T d)
    (e : Mark F t a) (v : block a.1 = r) : Track F t d a := by
  apply Classical.byContradiction;intro bad
  let P := fun g => ∃ j, Mark F t (j,g) ∧ block j = r ∧ ¬ Track F t d (j,g)
  obtain ⟨A,h,G,y,⟨j,m,u,l⟩,n⟩ := firstIn P F.reverse
    ⟨a.2,List.mem_reverse.mpr e.1,a.1,e,v,bad⟩
  have f : F = G.reverse ++ h :: A.reverse := by
    have := congrArg List.reverse y;simpa using this
  obtain ⟨b,w⟩ := successor p m
  rcases continueBit m w with k|k
  · have g := laterChild p f w.1 w.2.2.2.1
    exact n _ (List.mem_reverse.mp g) ⟨b.1,k,(inRegion w).trans u,fun x => l (.step m w x)⟩
  change b ∈ collide F (block j) t at k
  rw [u] at k
  have eq := z.2.2.2.2.2.2.2 _ _ k
  subst b;exact l (.stop m w)

end
end MC.Cut.Strip.Trail
