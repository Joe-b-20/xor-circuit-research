import TrailConservation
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
theorem entryPair (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (a : Spot) (u : T.getLsbD t) :
    a ∈ entries F r t ↔ a = (i,h) ∨ a = (j,k) := by
  rw [entryMem]
  constructor
  · rintro ⟨e,l⟩
    exact q.ports.only _ _ e l.1 l.2.1 (lostEntry p l)
  rintro (rfl|rfl)
  · exact ⟨q.ports.oi,(portBit p q.ports.left q.ports.lused).mp (by rw [q.left];exact u)⟩
  exact ⟨q.ports.oj,(portBit p q.ports.right q.ports.rused).mp (by rw [q.right];exact u)⟩

theorem twoImports (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (u : T.getLsbD t) : (entries F r t).length = 2 := by
  have m := entryPair p q (t:=t)
  have n : (i,h) ≠ (j,k) := fun w => q.ports.diff (Prod.mk.inj w).2
  have y : (entries F r t).Nodup := ((slotsDistinct p).filter _).filter _
  have z : [(i,h),(j,k)].Nodup := by simp only [List.nodup_cons,List.mem_singleton];simp [n]
  apply Nat.le_antisymm
  · exact subLen y (ys:=[(i,h),(j,k)]) (fun x f => by
      rw [List.mem_cons,List.mem_singleton];exact (m x u).mp f)
  exact subLen z (fun x f => (m x u).mpr (by rwa [List.mem_cons,List.mem_singleton] at f))

theorem imported (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (w : block a.1 = r) (e : Lens.entry F t a.1 a.2) :
    incoming F a.1 a.2 = T := by
  have d : a = (i,h) ∨ a = (j,k) := q.ports.only _ _ w e.1 e.2.1 (lostEntry p e)
  rcases d with rfl|rfl
  · exact q.left
  exact q.right

theorem collideRest (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (b : a ∈ collide F r t) :
    rest a.1 a.2.1 = T ∧ rest a.1 a.2.2 = T := by
  obtain ⟨e,v⟩ := List.mem_filter.mp b
  obtain ⟨m,u,z,d⟩ := localMem.mp e
  obtain ⟨l,y⟩ := Bool.and_eq_true_iff.mp v
  have s := (List.mem_filter.mp u).1
  obtain ⟨v1,v2⟩ := parents p m
  obtain ⟨u1,u2⟩ := p.closed _ m _ s (used u)
  have form (x : Mask) (w : x ∈ wires F) (h : usedAt F a.1 x) (o : x.getLsbD t)
      (n : x ∉ stage F) : rest a.1 x = T := by
    have g := (restBit (i:=a.1)).mpr ⟨d,o⟩
    exact (q.narrow _ s z _ w h n).resolve_left (fun a => by simp [a] at g)
  by_cases a1 : a.2.1 ∈ stage F
  · have e1 : Lens.entry F t a.1 a.2 := ⟨m,u,d,.inl ⟨a1,l⟩⟩
    have y1 := imported p q (a:=a) z e1
    have n : a.2.2 ∉ stage F := by
      intro a2
      have b := congrArg (fun x : Mask => x.getLsbD t) (stageDisjoint p m u a1 a2)
      simp [l,y] at b
    exact ⟨by simpa [Flow.incoming,rawIn,a1,n] using y1,form _ v2 u2 y n⟩
  refine ⟨form _ v1 u1 l a1,?_⟩
  by_cases a2 : a.2.2 ∈ stage F
  · have f := imported p q (a:=a) (t:=t) z ⟨m,u,d,.inr ⟨a2,y⟩⟩
    simpa [Flow.incoming,rawIn,a1,a2] using f
  exact form _ v2 u2 y a2

theorem coincide (p : Valid F) (q : Channel F (atBlock r) T i h j k)
    (b : a ∈ collide F r t) {l : Nat} (u : T.getLsbD l) :
    a ∈ collide F r l := by
  obtain ⟨y,z⟩ := collideRest p q b
  obtain ⟨m,n,e,_⟩ := localMem.mp (List.mem_filter.mp b).1
  obtain ⟨d,v⟩ := restBit.mp (show (rest a.1 a.2.1).getLsbD l by rw [y];exact u)
  have w := restBit.mp (show (rest a.1 a.2.2).getLsbD l by rw [z];exact u)
  exact List.mem_filter.mpr ⟨localMem.mpr ⟨m,n,e,d⟩,Bool.and_eq_true_iff.mpr ⟨v,w.2⟩⟩

end
end MC.Cut.Strip.Trail
