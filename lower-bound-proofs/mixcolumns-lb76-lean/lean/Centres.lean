import Model

namespace MC.Centres
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {G H : List Gate} {x y d c : Mask} {L : List Mask}

def Has (G : List Gate) (x : Mask) := x = 0 ∨ x ∈ wires G
def Extends (G H : List Gate) := ∀ x, Has G x → Has H x
def Centred (G : List Gate) (L : List Mask) :=
  ∀ x ∈ L, ∃ c ∈ L, ∀ y ∈ L, Has G (y ^^^ c)

theorem refl (G : List Gate) : Extends G G := fun _ h => h

theorem Centred.weaken (s : Centred G L) (e : Extends G H) : Centred H L := by
  intro x m
  obtain ⟨c,k,f⟩ := s x m
  exact ⟨c,k,fun y n => e _ (f y n)⟩

theorem singleton (G : List Gate) (x : Mask) : Centred G [x] := by
  intro _ _
  exact ⟨x,List.mem_cons_self,by intro y m; have := List.mem_singleton.mp m; left; bv_decide⟩

/-- Zero is only a bookkeeping value. Equal inputs, or an XOR with zero,
    never require adding a physical gate in the derived program. -/
theorem step (w : wellFormed G) (a : Has G x) (b : Has G y) :
    ∃ H, wellFormed H ∧ H.length ≤ G.length + 1 ∧ Extends G H ∧ Has H (x ^^^ y) := by
  rcases a with rfl|a
  · exact ⟨G,w,by omega,refl _,by simpa using b⟩
  rcases b with rfl|b
  · exact ⟨G,w,by omega,refl _,by simpa using (show Has G x from .inr a)⟩
  refine ⟨(x,y)::G,wf_cons.mpr ⟨⟨a,b⟩,w⟩,by simp,?_,.inr List.mem_cons_self⟩
  exact fun _ h => h.imp id (List.mem_cons_of_mem _)

private theorem small (s : Centred G L) (k : x ∈ L) (h : L.length ≤ 2) :
    ∀ y ∈ L, Has G (y ^^^ x) := by
  obtain ⟨c,q,f⟩ := s x k
  intro y m
  by_cases a : x = y
  · left; bv_decide
  have eq : x = c ∨ y = c := by
    match L with
    | [] => simp at k
    | [_] => simp at k m q;grind
    | [_,_] => simp at k m q;grind
    | _::_::_::_ => simp at h
  rcases eq with rfl|rfl
  · exact f _ m
  rw [BitVec.xor_comm];exact f _ k

/-- Attaching y to x by the already available difference y XOR x.
    On the first two attachments the centre can be moved to x for free. -/
theorem attach (w : wellFormed G) (s : Centred G L) (k : x ∈ L) (d : Has G (y ^^^ x)) :
    ∃ H, wellFormed H ∧ H.length ≤ G.length + (if 3 ≤ L.length then 1 else 0) ∧
      Extends G H ∧ Centred H (y::L) := by
  by_cases h : 3 ≤ L.length
  · obtain ⟨c,m,f⟩ := s x k
    obtain ⟨H,a,b,e,j⟩ := step w d (f _ k)
    rw [show y ^^^ x ^^^ (x ^^^ c) = y ^^^ c by bv_decide] at j
    refine ⟨H,a,by simpa [h] using b,e,?_⟩
    intro _ _
    refine ⟨c,List.mem_cons_of_mem _ m,?_⟩
    intro z v
    rcases List.mem_cons.mp v with rfl|t
    · exact j
    exact e _ (f _ t)
  refine ⟨G,w,by omega,refl _,?_⟩
  intro _ _
  refine ⟨x,List.mem_cons_of_mem _ k,?_⟩
  intro z v
  rcases List.mem_cons.mp v with rfl|t
  · exact d
  exact small s k (by omega) _ t

end MC.Centres
