import CutStage
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2700000
set_option maxRecDepth 7700
variable {F G T : List Gate} {U W : Word} {tag : Gate → Mask} {g : Gate} {j : Nat}

structure Forward (F : List Gate) (U : Word) : Prop where
  ok : Run false F
  fr : Fresh F
  recd : Record F (originKey false) U

theorem direct (p : Duality false F T U) : Forward F U := ⟨p.ok,p.fr,p.recd⟩

def coord (i : Nat) : Test := fun x => x.getLsbD i

theorem evalBoard (n : W.Nodup) {A : Board} (s : primary A ⊆ W) (i : Nat) :
    pairing (coord i) W (vector A) = pull A i := by
  induction A with
  | nil => exact emptyPair _ _
  | cons a A ih =>
    obtain ⟨u,v⟩ := List.cons_subset.mp s
    rw [vecCons,linear,point _ n,ih v]
    simp [u,coord,pull]

theorem unitReadout (d : Reverse.Vector) {i : Nat} (m : i ∈ List.range 32) :
    pairing (coord i) inputs d = d (unit i) := by
  have one := (show ∀ k ∈ List.range 32, inputs.filter (coord k) = [unit k] by native_decide) _ m
  have f (L : Word) : pairing (coord i) L d = xx ((L.filter (coord i)).map d) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      change (if coord i x then d x else 0) ^^^ pairing (coord i) L d = _
      rw [ih,List.filter_cons]
      split <;> simp [xx]
  rw [f,one];simp [xx]

theorem eliminate (w : wellFormed F) (r : Fresh F) (d : Reverse.Vector)
    (o : ∀ x, x ∉ wires F → d x = 0)
    (q : ∀ i, pairing (coord i) (wires F) d = 0) :
    ∃ U, Record F d U := by
  induction F generalizing d with
  | nil =>
    have a : d = Reverse.blank := by
      funext x
      by_cases m : x ∈ inputs
      · obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
        exact (unitReadout d u).symm.trans (q i)
      exact o _ m
    rw [a];exact ⟨[],Record.nil⟩
  | cons g G ih =>
    obtain ⟨⟨a,b⟩,v⟩ := wf_cons.mp w
    let z := d (val g)
    let e := bump g z ⊕ₘ d
    have h : ∀ x, x ∉ wires G → e x = 0 := by
      intro x m
      have l : g.1 ≠ x := fun eq => m (eq ▸ a)
      have u : g.2 ≠ x := fun eq => m (eq ▸ b)
      by_cases c : val g = x
      · subst x;simp [e,bump,addV,unitV,l,u,z]
      have k := o x (by simp [m,Ne.symm c])
      simp [e,bump,addV,unitV,l,u,c,k]
    have t (i) : pairing (coord i) (wires G) e = 0 := by
      have m := allWires (wf_cons.mpr ⟨⟨a,b⟩,v⟩) (List.mem_cons_self (a:=g) (l:=G))
      have s : parity (coord i) (eqn g) = false := by simp [parity,eqn,coord,val];bv_decide
      have k : pairing (coord i) (wires (g::G)) e = 0 := by
        rw [show e = _ from rfl,linear,atGate _ (wiresND r) m,s,if_neg (by decide),q];rfl
      change (if coord i (val g) then e (val g) else 0) ^^^ pairing (coord i) (wires G) e = 0 at k
      simpa [h _ r.1] using k
    obtain ⟨V,bill⟩ := ih v r.2 e h t
    have k : bump g z ⊕ₘ e = d := by funext x;simp [e,addV,← BitVec.xor_assoc]
    exact ⟨z::V,k ▸ Record.step g z bill⟩

theorem buildForward (h : Computes F) (fr : Fresh F) : ∃ U, Forward F U := by
  have ok := asRun h
  have q : ∀ i, pairing (coord i) (wires F) (originKey false) = 0 := by
    intro i
    obtain ⟨a,_,c,_⟩ := endpoints false
    have l : primary (start false) ⊆ wires F := by
      rw [a];exact fun _ m => ok.2 (List.mem_append.mpr (.inr m))
    have r : primary (stop false) ⊆ wires F := by
      rw [c];exact fun _ m => List.mem_append.mpr (.inr m)
    rw [originKey,linear,evalBoard (wiresND fr) l,evalBoard (wiresND fr) r,matrix_ok,BitVec.xor_self];rfl
  obtain ⟨U,r⟩ := eliminate h.1 fr _ (fun _ m => away (fun a => m (ok.2 a))) q
  exact ⟨U,ok,fr,r⟩

theorem reduce (w : wellFormed G) :
    ∃ F : List Gate, F.Sublist G ∧ wellFormed F ∧ Fresh F ∧ wires G ⊆ wires F := by
  induction G with
  | nil => exact ⟨[],List.Sublist.refl _,rfl,True.intro,List.Subset.refl _⟩
  | cons g G ih =>
    obtain ⟨⟨a,b⟩,v⟩ := wf_cons.mp w
    obtain ⟨F,s,k,r,l⟩ := ih v
    by_cases m : val g ∈ wires F
    · exact ⟨F,s.cons _,k,r,List.cons_subset.mpr ⟨m,l⟩⟩
    exact ⟨g::F,s.cons₂ _,wf_cons.mpr ⟨⟨l a,l b⟩,k⟩,⟨m,r⟩,List.cons_subset.mpr
      ⟨List.mem_cons_self,fun _ u => List.mem_cons_of_mem _ (l u)⟩⟩
#print axioms MC.Cut.Strip.buildForward
end MC.Cut.Strip
