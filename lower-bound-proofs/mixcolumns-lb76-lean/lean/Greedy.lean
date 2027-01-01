import SlotDistance
namespace MC.Distance
open MC.Short MC.Sharing MC.Slots
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

def Kills (f : Test) (L : List Term) := ∀ r ∈ L, f r.2 = false

theorem killsFold {f : Test} {L : List Term} (ad : Additive f) (h : Kills f L) :
    f (fold L).2 = false := by
  induction L with
  | nil => exact Mark.addZero ad
  | cons x L ih =>
    change f (x.2 ^^^ (fold L).2) = false
    rw [ad,h _ List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))]
    rfl

theorem basis (S : Word) (P : List Nat) (p : P ⊆ pool) :
    ∃ L : List Term, (L.map Prod.fst).Sublist P ∧ (∀ r ∈ L, valid S r) ∧ Free L ∧
      ∀ f : Test, Additive f → Kills f L → ∀ i ∈ P, ∀ z, valid S (i,z) → f z = false := by
  induction P with
  | nil => exact ⟨[],.slnil,by simp,by simp [Free],by simp⟩
  | cons i P ih =>
    obtain ⟨L,l,v,b,c⟩ := ih (fun _ m => p (List.mem_cons_of_mem _ m))
    by_cases a : ∃ z, valid S (i,z) ∧ ∃ f : Test, Additive f ∧ Kills f L ∧ f z ≠ false
    · obtain ⟨z,u,f,ad,k,d⟩ := a
      refine ⟨(i,z)::L,.cons₂ _ l,?_,?_,?_⟩
      · intro r m
        rcases List.mem_cons.mp m with rfl|h
        · exact u
        exact v _ h
      · intro U sub ne e
        rcases List.sublist_cons_iff.mp sub with h|⟨R,rfl,r⟩
        · exact b _ h ne e
        change z ^^^ (fold R).2 = 0 at e
        have t := ad z (fold R).2
        rw [e,Mark.addZero ad,killsFold ad (fun _ m => k _ (r.subset m)),Bool.xor_false] at t
        exact d t.symm
      · intro g ag kg j m y yv
        rcases List.mem_cons.mp m with rfl|h
        · rw [unique (p List.mem_cons_self) yv u]
          exact kg _ List.mem_cons_self
        exact c _ ag (fun _ m => kg _ (List.mem_cons_of_mem _ m)) _ h y yv
    refine ⟨L,.cons _ l,v,b,?_⟩
    intro f ad k j m y yv
    rcases List.mem_cons.mp m with rfl|h
    · exact Classical.byContradiction fun d => a ⟨y,yv,f,ad,k,d⟩
    exact c _ ad k _ h y yv

end MC.Distance
