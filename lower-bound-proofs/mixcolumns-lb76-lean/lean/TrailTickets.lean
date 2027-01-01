import TrailNext
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

abbrev Ticket := Spot × Mask
def within (F : List Gate) (r t : Nat) :=
  (slots F).filter fun a => decide (block a.1 = r ∧ awayAt a.1 t)
def markedHere (F : List Gate) (r t : Nat) :=
  (within F r t).filter fun a => (val a.2).getLsbD t
def collide (F : List Gate) (r t : Nat) :=
  (within F r t).filter fun a => a.2.1.getLsbD t && a.2.2.getLsbD t
def entries (F : List Gate) (r t : Nat) :=
  (within F r t).filter fun a => decide (Lens.entry F t a.1 a.2)
def tickets (F : List Gate) (r t : Nat) :=
  (((within F r t).filter fun a => a.2.1.getLsbD t).map fun a => (a,a.2.1)) ++
  (((within F r t).filter fun a => a.2.2.getLsbD t).map fun a => (a,a.2.2))
def emitters (F : List Gate) (r t : Nat) :=
  ((entries F r t).map fun a => (true,a)) ++
  ((markedHere F r t).map fun a => (false,a))

theorem localMem : a ∈ within F r t ↔
    a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ block a.1 = r ∧ awayAt a.1 t := by
  constructor
  · intro w
    obtain ⟨m,v⟩ := List.mem_filter.mp w
    obtain ⟨i,s,n⟩ := List.mem_flatMap.mp m
    obtain ⟨g,z,rfl⟩ := List.mem_map.mp n
    obtain ⟨l,h⟩ := List.mem_filter.mp z
    exact ⟨l,List.mem_filter.mpr ⟨s,h⟩,of_decide_eq_true v⟩
  rintro ⟨m,u,y⟩
  exact List.mem_filter.mpr ⟨slot m u,decide_eq_true y⟩

theorem markMem : a ∈ markedHere F r t ↔ block a.1 = r ∧ Mark F t a := by
  simp only [markedHere,List.mem_filter,localMem,Mark]
  exact ⟨fun ⟨⟨m,u,y,z⟩,w⟩ => ⟨y,m,u,z,w⟩,fun ⟨y,m,u,z,w⟩ => ⟨⟨m,u,y,z⟩,w⟩⟩

theorem entryMem : a ∈ entries F r t ↔ block a.1 = r ∧ Lens.entry F t a.1 a.2 := by
  simp only [entries,List.mem_filter,localMem,decide_eq_true_eq]
  exact ⟨fun ⟨⟨_,_,y,_⟩,e⟩ => ⟨y,e⟩,fun ⟨y,e⟩ => ⟨⟨e.1,e.2.1,y,e.2.2.1⟩,e⟩⟩

theorem ticketMem : (a,x) ∈ tickets F r t ↔
    a ∈ within F r t ∧ x.getLsbD t ∧ (x = a.2.1 ∨ x = a.2.2) := by
  constructor
  · intro w
    rcases List.mem_append.mp w with m|m <;>
      obtain ⟨y,z,e⟩ := List.mem_map.mp m <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e <;>
      exact ⟨(List.mem_filter.mp z).1,(List.mem_filter.mp z).2,by simp⟩
  rintro ⟨m,v,e⟩
  apply List.mem_append.mpr
  rcases e with rfl|rfl
  · exact .inl (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,v⟩,rfl⟩)
  exact .inr (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,v⟩,rfl⟩)

theorem countTickets (F : List Gate) (r t : Nat) :
    (tickets F r t).length = (markedHere F r t).length + 2*(collide F r t).length := by
  unfold tickets markedHere collide
  rw [List.length_append,List.length_map,List.length_map]
  generalize within F r t = L
  induction L with
  | nil => rfl
  | cons y L ih =>
    simp only [val,BitVec.getLsbD_xor] at ih ⊢
    simp only [List.filter_cons]
    cases y.2.1.getLsbD t <;> cases y.2.2.getLsbD t <;> simp at ih ⊢ <;> omega

theorem ticketsND (p : Valid F) (r t : Nat) : (tickets F r t).Nodup := by
  have y : (within F r t).Nodup := (slotsDistinct p).filter _
  refine List.nodup_append.mpr ⟨injMapND (y.filter _) (fun _ _ _ _ e => (Prod.mk.inj e).1),injMapND (y.filter _) (fun _ _ _ _ e => (Prod.mk.inj e).1),?_⟩
  intro x v z u e
  obtain ⟨a,w,rfl⟩ := List.mem_map.mp v
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
  obtain ⟨rfl,d⟩ := Prod.mk.inj e
  have h := localMem.mp (List.mem_filter.mp w).1
  apply Flow.nonzero p h.2.1
  simp [val,d]

theorem emittersND (p : Valid F) (r t : Nat) : (emitters F r t).Nodup := by
  have y : (within F r t).Nodup := (slotsDistinct p).filter _
  refine List.nodup_append.mpr ⟨injMapND (y.filter _) (by simp),injMapND (y.filter _) (by simp),?_⟩
  intro x v z u e
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp v
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp u
  simp at e

end
end MC.Cut.Strip.Trail
