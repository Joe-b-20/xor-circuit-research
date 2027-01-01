import FlowSharp
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

abbrev Spot := Nat × Gate
variable {a b d : Spot}

/-- A charge carrying bit t outside its window. -/
def Mark (F : List Gate) (t : Nat) (a : Spot) :=
  a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ awayAt a.1 t ∧ (val a.2).getLsbD t

/-- The source group for a consumer is determined by the handoff rule. -/
def Sends (F : List Gate) (t : Nat) (a b : Spot) :=
  b.2 ∈ F ∧ b.1 ∈ usesAt F b.2 ∧ awayAt b.1 t ∧
  Child a.2 b.2 ∧ place F (val a.2) b.1 = a.1

def ForkAt (F : List Gate) (t : Nat) (a : Spot) :=
  Mark F t a ∧ ∃ b d, Sends F t a b ∧ Sends F t a d ∧ b ≠ d

structure Point where
  t : Nat
  i : Nat
  v : Gate
  earlier : List Gate
  later : List Gate

variable {c : Point}
def tip (c : Point) : Spot := (c.i,c.v)
def front (F : List Gate) (c : Point) (j : Nat) :=
  if j < c.i then F else if j = c.i then c.v :: c.earlier else []
def back (F : List Gate) (c : Point) (j : Nat) :=
  if j < c.i then [] else if j = c.i then c.later else F

structure Good (F : List Gate) (c : Point) : Prop where
  ok : Valid F
  split : F = c.later ++ c.v :: c.earlier
  mark : Mark F c.t (tip c)
  first : ∀ a, a.2 ∈ front F c a.1 → block a.1 = block c.i → ForkAt F c.t a → a = tip c

theorem firstIn {α : Type} (P : α → Prop) (L : List α) (e : ∃ x ∈ L, P x) :
    ∃ A x B, L = A ++ x :: B ∧ P x ∧ ∀ y ∈ B, ¬P y := by
  induction L with
  | nil => simp at e
  | cons x L ih =>
    by_cases w : ∃ y ∈ L, P y
    · obtain ⟨A,y,B,r,f,l⟩ := ih w
      exact ⟨x::A,y,B,by rw [r];rfl,f,l⟩
    obtain ⟨y,m,f⟩ := e
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨[],y,L,rfl,f,fun z n h => w ⟨z,n,h⟩⟩
    exact (w ⟨y,m,f⟩).elim

theorem firstFork (p : Valid F) (e : ForkAt F t (i,g)) :
    ∃ c, Good F c ∧ ForkAt F c.t (tip c) ∧ c.t = t ∧ block c.i = block i := by
  induction i using Nat.strongRecOn generalizing g with
  | ind i ih =>
    by_cases u : ∃ j, j < i ∧ block j = block i ∧ ∃ h, ForkAt F t (j,h)
    · obtain ⟨j,l,d,h,v⟩ := u
      obtain ⟨c,q,x,y,z⟩ := ih j l v
      exact ⟨c,q,x,y,z.trans d⟩
    obtain ⟨A,h,B,w,f,n⟩ := firstIn (fun k => ForkAt F t (i,k)) F ⟨g,e.1.1,e⟩
    refine ⟨⟨t,i,h,B,A⟩,⟨p,w,f.1,?_⟩,f,rfl,rfl⟩
    rintro ⟨j,k⟩ m region v
    change k ∈ (if j < i then F else if j = i then h :: B else []) at m
    rw [if_neg (fun l => u ⟨j,l,region,k,v⟩)] at m
    split at m
    next l =>
      subst j
      rcases List.mem_cons.mp m with rfl|b
      · rfl
      exact (n _ b v).elim
    contradiction

theorem Good.decomp (q : Good F c) (j : Nat) :
    F = back F c j ++ front F c j := by
  unfold back front;split
  · rfl
  split
  · exact q.split
  simp

theorem Good.dom (q : Good F c) (j : Nat) :
    back F c j ⊆ F ∧ front F c j ⊆ F ∧ ∀ g ∈ back F c j, g ∉ front F c j := by
  have w := gatesND q.ok.fr
  rw [q.decomp j] at w
  refine ⟨fun _ m => ?_,fun _ m => ?_,fun _ a b => (List.nodup_append.mp w).2.2 _ a _ b rfl⟩
  · exact (q.decomp j).symm ▸ List.mem_append_left (front F c j) m
  exact (q.decomp j).symm ▸ List.mem_append_right (back F c j) m

theorem tailWF (w : wellFormed (A ++ B)) : wellFormed B := by
  induction A with
  | nil => exact w
  | cons g A ih => exact ih (wf_cons.mp w).2

theorem Good.wf (q : Good F c) (j : Nat) : wellFormed (front F c j) :=
  tailWF (A:=back F c j) (by rw [← q.decomp];exact q.ok.ok.1)

theorem Good.pos (q : Good F c) : c.i ∈ positions :=
  (List.mem_filter.mp q.mark.2.1).1

theorem used (u : i ∈ usesAt F g) : usedAt F i (val g) :=
  (Bool.and_eq_true_iff.mp (List.mem_filter.mp u).2).1

theorem source (p : Valid F) (s : i ∈ positions) (u : usedAt F i x)
    (m : x ∈ wires G) (n : x ∉ stage F) :
    ∃ h ∈ G, val h = x ∧ place F x i ∈ usesAt F h := by
  obtain ⟨h,k,r⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
    (fun a => n ((stageInfo p.fr).1 a)))
  subst x
  exact ⟨h,k,rfl,charged s u n⟩

theorem placeLe (F : List Gate) (x : Mask) (j : Nat) : place F x j ≤ j := by
  unfold place;split <;> omega

theorem leftOf (m : g ∈ front F c i) : i ≤ c.i := by
  unfold front at m;split at m
  · omega
  split at m
  · omega
  contradiction

theorem rightOf (m : g ∈ back F c i) : c.i ≤ i := by
  unfold back at m;split at m
  · contradiction
  omega

end
end MC.Cut.Strip.Trail
