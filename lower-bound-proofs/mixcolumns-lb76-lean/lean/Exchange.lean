import Innovations
namespace MC.Reverse
open MC.Sharing MC.Short
set_option maxHeartbeats 3000000

abbrev Board := List (Mask × Mask)
def piece (v : Mask) (p : Bool) : Test := fun x => (v == x) && p
def plus (s t : Test) : Test := fun x => s x ^^ t x
infixl:65 " ⊻ " => plus
def empty : Test := fun _ => false

@[simp] theorem same (f : Test) : f ⊻ f = empty := by funext x; simp [plus,empty]
@[simp] theorem cancel (a b c : Test) : a ⊻ b ⊻ (b ⊻ c) = a ⊻ c := by
  funext x;simp [plus,← Bool.xor_assoc,Bool.xor_assoc (a x) (b x) (b x)]
theorem commute (a b : Test) : a ⊻ b = b ⊻ a := by funext x;exact Bool.xor_comm _ _
def delta (g : Gate) (p : Bool) := piece (val g) p ⊻ piece g.1 p ⊻ piece g.2 p

/-- The reverse weight of a gate. Each gate contributes 12 units of budget. -/
def wt (g : Gate) (p : Bool) : Int :=
  if oddMask g.1 then (if oddMask g.2 then 12 else 0)
  else if oddMask g.2 then 0 else if p then 10 else 4

inductive Bill : List Gate → Test → Int → Prop where
  | nil : Bill [] empty 0
  | pay {gs : List Gate} {d s} (g : Gate) (p : Bool) :
      Bill gs d s → Bill (g::gs) (delta g p ⊻ d) (wt g p + s)

variable {A B C : Board} {gs ds : List Gate} {s t : Int} {f h : Test}
theorem Bill.add (p : Bill gs f s) (q : Bill ds h t) : Bill (gs ++ ds) (f ⊻ h) (s+t) := by
  induction p with
  | nil =>
    rw [show empty ⊻ h = h by funext x;simp [plus,empty],Int.zero_add]
    exact q
  | @pay L d u g w _ ih =>
    rw [List.cons_append,Int.add_assoc,
      show delta g w ⊻ d ⊻ h = delta g w ⊻ (d ⊻ h) by funext x; simp [plus]]
    exact .pay _ _ ih

theorem Bill.range (p : Bill gs f s) : 0 ≤ s ∧ s ≤ 12 * (gs.length : Int) := by
  induction p with
  | nil => simp
  | pay g w _ ih =>
    rw [List.length_cons]
    unfold wt;split <;> split <;> try split
    all_goals omega

theorem Bill.outside (p : Bill gs f s) (wf : wellFormed gs) (x : Mask) (m : x ∉ wires gs) :
    f x = false := by
  induction p with
  | nil => rfl
  | pay g w _ ih =>
    obtain ⟨⟨a,b⟩,u⟩ := wf_cons.mp wf
    rw [wires_cons,List.mem_cons,not_or] at m
    have l : g.1 ≠ x := fun e => m.2 (e ▸ a)
    have r : g.2 ≠ x := fun e => m.2 (e ▸ b)
    simp [plus,piece,delta,ih u m.2,beq_false_of_ne l,beq_false_of_ne r,beq_false_of_ne (Ne.symm m.1)]

theorem Bill.unique (p : Bill gs f s) (q : Bill gs f t) (wf : wellFormed gs)
    (fr : Fresh gs) : s = t := by
  suffices ∀ d v, Bill gs d v → f = d → s = v from this _ _ q rfl
  clear q
  induction p with
  | nil =>
    intro _ _ b _;cases b;rfl
  | @pay L d u g w bill ih =>
    intro _ _ b e
    obtain ⟨m,fr⟩ := fr
    obtain ⟨⟨a,c⟩,wf⟩ := wf_cons.mp wf
    cases b with
    | @pay _ k v _ w' bill' =>
      have l : g.1 ≠ val g := fun e => m (e ▸ a)
      have r : g.2 ≠ val g := fun e => m (e ▸ c)
      have wq := congrFun e (val g)
      simp [plus,piece,delta,beq_false_of_ne l,beq_false_of_ne r,bill.outside wf _ m,bill'.outside wf _ m] at wq
      subst w'
      have dk : d = k := by
        funext x;exact Bool.xor_right_inj.mp (congrFun e x)
      rw [ih wf fr k v bill' dk]

def left (A : Board) (x : Mask) :=
  A.foldr (fun t b => piece t.1 (oddMask t.2) x ^^ b) false
def right (A : Board) (x : Mask) :=
  A.foldr (fun t b => piece t.2 (oddMask t.1) x ^^ b) false
def pull (A : Board) (i : Nat) :=
  A.foldr (fun t b => (if t.1.getLsbD i then t.2 else 0) ^^^ b) 0
def side (A : Board) := A.map Prod.snd

structure Exchange (A B : Board) (gs ds : List Gate) (s t : Int) : Prop where
  forward : Bill gs (left A ⊻ left B) s
  back : Bill ds (right A ⊻ right B) t
  matrix : ∀ i, pull A i = pull B i
  build : ∀ seed : List Gate, wellFormed seed → side A ⊆ wires seed →
    wellFormed (ds ++ seed) = true ∧ side B ⊆ wires (ds ++ seed) ∧ wires seed ⊆ wires (ds ++ seed)

theorem triv (A : Board) : Exchange A A [] [] 0 0 := by
  constructor
  · rw [same];exact .nil
  · rw [same];exact .nil
  · exact fun _ => rfl
  · exact fun _ wf sub => ⟨wf,sub,fun _ m => m⟩

theorem Exchange.next {ks ls : List Gate} {u v : Int} (p : Exchange A B gs ds s t)
    (q : Exchange B C ks ls u v) : Exchange A C (gs++ks) (ls++ds) (s+u) (t+v) := by
  constructor
  · simpa only [cancel] using p.forward.add q.forward
  · have e : right B ⊻ right C ⊻ (right A ⊻ right B) = right A ⊻ right C := by
      rw [commute (right B ⊻ right C),cancel]
    simpa only [e,Int.add_comm v t] using q.back.add p.back
  · exact fun i => (p.matrix i).trans (q.matrix i)
  · intro seed wf sub
    rw [List.append_assoc]
    obtain ⟨w,o,k⟩ := p.build seed wf sub
    obtain ⟨w',o',k'⟩ := q.build _ w o
    exact ⟨w',o',List.Subset.trans k k'⟩

theorem permute (p : A.Perm B) : Exchange A B [] [] 0 0 := by
  have a : left A = left B ∧ right A = right B ∧ ∀ i, pull A i = pull B i := by
    induction p with
    | nil => exact ⟨rfl,rfl,fun _ => rfl⟩
    | cons x p ih =>
      obtain ⟨l,r,m⟩ := ih
      exact ⟨by funext i;exact congrArg (fun b => piece x.1 (oddMask x.2) i ^^ b) (congrFun l i),
        by funext i;exact congrArg (fun b => piece x.2 (oddMask x.1) i ^^ b) (congrFun r i),
        by intro i; unfold pull at *;simp only [List.foldr_cons,m]⟩
    | swap =>
      refine ⟨?_,?_,?_⟩
      · funext i;simp [left,Bool.xor_left_comm]
      · funext i;simp [right,Bool.xor_left_comm]
      · intro i;unfold pull;rw [List.foldr_cons,List.foldr_cons,List.foldr_cons,List.foldr_cons]
        rw [← BitVec.xor_assoc,← BitVec.xor_assoc];congr 1;apply BitVec.xor_comm
    | trans _ _ ih jh => exact ⟨ih.1.trans jh.1,ih.2.1.trans jh.2.1,fun i => (ih.2.2 i).trans (jh.2.2 i)⟩
  constructor
  · rw [a.1,same];exact .nil
  · rw [a.2.1,same];exact .nil
  · exact a.2.2
  · exact fun _ wf h => ⟨wf,fun _ m => h ((p.map _).mem_iff.mpr m),fun _ m => m⟩
end MC.Reverse
