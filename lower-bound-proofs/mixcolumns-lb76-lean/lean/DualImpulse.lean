import CoreGlobal
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Matching
set_option maxHeartbeats 4300000
set_option maxRecDepth 8000
variable {gs : List Gate} {t : Bool} {U W : Word} {g j : Gate} {d : Vector}

/-- A unit error inserted at one gate and propagated through all the others. -/
def Pulse (gs : List Gate) (g : Gate) (f : Test) :=
  Zero f inputs ∧ ∀ j ∈ gs, parity f (eqn j) = (j == g)

theorem gatesND (h : Fresh gs) : gs.Nodup := by
  induction gs with
  | nil => simp
  | cons g G ih =>
    exact List.nodup_cons.mpr ⟨fun m => h.1 (tailVal (List.mem_map_of_mem m)),ih h.2⟩

theorem wiresND (h : Fresh gs) : (wires gs).Nodup := by
  induction gs with
  | nil => exact (List.nodup_append.mp (endpoints false).2.2.2.2.2.2.1).1
  | cons g G ih => exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

theorem pulse (wf : wellFormed gs) (fr : Fresh gs) (g : Gate) : ∃ f, Pulse gs g f := by
  induction gs with
  | nil => exact ⟨fun _ => false,fun _ _ => rfl,by simp⟩
  | cons j G ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    obtain ⟨f,z,k⟩ := ih w fr.2
    let u := f j.1 ^^ (f j.2 ^^ (j == g))
    let F : Test := fun x => if x = val j then u else f x
    have old (x) (m : x ∈ wires G) : F x = f x := if_neg (fun (e : x = val j) => fr.1 (e ▸ m))
    refine ⟨F,fun x i => (old _ (List.mem_append.mpr (.inr i))).trans (z x i),?_⟩
    intro l m
    rcases List.mem_cons.mp m with rfl|m
    · have v : F (val l) = u := if_pos rfl
      simp only [parity,eqn,List.foldr_cons,List.foldr_nil,Bool.xor_false,old _ a,old _ b,v,u]
      bv_decide
    have p := allWires w m
    simp only [parity,eqn,List.foldr_cons,List.foldr_nil,old _ (p (by simp [eqn] : l.1 ∈ eqn l)),
      old _ (p (by simp [eqn] : l.2 ∈ eqn l)),old _ (p (by simp [eqn] : val l ∈ eqn l))]
    exact k l m

def pairing (f : Test) (W : Word) (d : Vector) :=
  xx (W.map fun x => if f x then d x else 0)

theorem linear (f : Test) (W : Word) (d e : Vector) :
    pairing f W (d ⊕ₘ e) = pairing f W d ^^^ pairing f W e := by
  induction W with
  | nil => simp [pairing,xx]
  | cons x W ih =>
    simp only [pairing,xx,List.map_cons,List.foldr_cons,addV] at *
    rw [ih];split <;> bv_decide

theorem point (f : Test) (n : W.Nodup) (x r : Mask) :
    pairing f W (unitV x r) = if x ∈ W ∧ f x then r else 0 := by
  induction W with
  | nil => simp [pairing,xx]
  | cons a W ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp n
    specialize ih nd
    change (if f a then unitV x r a else 0) ^^^ pairing f W (unitV x r) = _
    rw [ih];by_cases m : x = a
    · subst x;simp [unitV,out]
    simp [unitV,m]

theorem atGate (f : Test) (n : W.Nodup) (s : eqn g ⊆ W) (r : Mask) :
    pairing f W (bump g r) = if parity f (eqn g) then r else 0 := by
  rw [bump,linear,linear,point f n,point f n,point f n]
  simp only [s (by simp [eqn] : val g ∈ eqn g),s (by simp [eqn] : g.1 ∈ eqn g),
    s (by simp [eqn] : g.2 ∈ eqn g),true_and,eqn,parity,List.foldr_cons,List.foldr_nil]
  bv_decide

theorem emptyPair (f : Test) (W : Word) : pairing f W Reverse.blank = 0 := by
  induction W with
  | nil => rfl
  | cons x W ih =>
    change (if f x then Reverse.blank x else 0) ^^^ pairing f W Reverse.blank = _
    simp [Reverse.blank] at ih ⊢;exact ih

theorem lookup (rec : Record gs d U) (nd : gs.Nodup) (n : W.Nodup)
    (sub : ∀ j ∈ gs, eqn j ⊆ W) (tag : Gate → Mask) (m : U = gs.map tag)
    (f : Test) (hit : ∀ j ∈ gs, parity f (eqn j) = (j == g)) :
    pairing f W d = if g ∈ gs then tag g else 0 := by
  induction rec with
  | nil => simp [emptyPair]
  | @step G a L k r z ih =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp nd
    obtain ⟨rfl,m1⟩ := List.cons.inj m
    have w := ih no (fun _ i => sub _ (List.mem_cons_of_mem _ i)) m1
      (fun _ i => hit _ (List.mem_cons_of_mem _ i))
    rw [linear,atGate f n (sub _ List.mem_cons_self),w,hit _ List.mem_cons_self]
    by_cases p : g = k
    · subst g;simp [ne]
    simp [p,Ne.symm p]

theorem tagged (rec : Record gs d U) (nd : gs.Nodup) : ∃ tag : Gate → Mask, U = gs.map tag := by
  induction rec with
  | nil => exact ⟨fun _ => 0,rfl⟩
  | @step G a L k r z ih =>
    obtain ⟨ne,no⟩ := List.nodup_cons.mp nd
    obtain ⟨tag,rfl⟩ := ih no
    refine ⟨fun g => if g = k then r else tag g,?_⟩
    rw [List.map_cons,if_pos rfl]
    exact congrArg (List.cons r) (List.map_congr_left fun x i => (if_neg (show x ≠ k from fun e => ne (e ▸ i))).symm)
end MC.Dual
