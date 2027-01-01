import RelayReserve
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
variable {K : List Nib}

def budgetPair (G : List Gate) (r : Nat) := (G.filter fun g => claim r (val g)).length

theorem payPair (a : r = 0 ∨ r = 3) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ H K, containsAll (startPair F r) H ∧
    (∀ x ∈ wires G, seeAt r x ∈ H.map val ++ startPair F r ∧ spansHigh r K x) ∧
    H.length + K.length ≤ budgetPair G r := by
  induction G with
  | nil =>
    exact ⟨[],[],True.intro,fun _ m => inputPair a m,by simp [budgetPair]⟩
  | cons g G ih =>
    obtain ⟨⟨m,n⟩,w⟩ := wf_cons.mp w
    obtain ⟨u,l⟩ := List.cons_subset.mp sub
    obtain ⟨H,K,c,z,s⟩ := ih w l
    obtain ⟨v,b⟩ := z _ m;obtain ⟨q,d⟩ := z _ n
    have lin : seeAt r (val g) = seeAt r g.1 ^^^ seeAt r g.2 := (Lens.linear r g).symm
    have add (f : Nib) : dot f (nib (r+1) (val g)) =
        (dot f (nib (r+1) g.1) ^^ dot f (nib (r+1) g.2)) := (dotAdd f (r+1)).add _ _
    by_cases y : claim r (val g)
    case neg =>
      have h := unclaimed a y
      refine ⟨H,K,c,?_,by simpa [budgetPair,y] using s⟩
      intro x mx
      rcases List.mem_cons.mp mx with rfl|e
      · refine ⟨List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_map_of_mem u,by simp [y]⟩)))),?_⟩
        intro k f _;rw [h.2.2 k];simp [dot]
      exact z _ e
    have cost : budgetPair (g::G) r = budgetPair G r + 1 := by simp [budgetPair,y]
    have skip (t : Nib) (e : seeAt r (val g) ∈ H.map val ++ startPair F r)
        (k : spansHigh r (t::K) (val g)) :
        ∃ H K, containsAll (startPair F r) H ∧
        (∀ x ∈ wires (g::G), seeAt r x ∈ H.map val ++ startPair F r ∧ spansHigh r K x) ∧
        H.length + K.length ≤ budgetPair (g::G) r := by
      refine ⟨H,t::K,c,?_,by rw [cost,List.length_cons];omega⟩
      intro x m;rcases List.mem_cons.mp m with rfl|m
      · exact ⟨e,k⟩
      exact ⟨(z _ m).1,(z _ m).2.more (fun _ j => List.mem_cons_of_mem _ j)⟩
    by_cases x : seeAt r g.1 = 0
    · refine skip (nib (r+1) g.1) (by simpa [lin,x] using q) ?_
      intro e f o
      have e1 : seeAt r g.2 ≠ 0 := by simpa [lin,x] using e
      rw [add,o _ List.mem_cons_self,d e1 f (fun _ j => o _ (List.mem_cons_of_mem _ j))];rfl
    by_cases t : seeAt r g.2 = 0
    · refine skip (nib (r+1) g.2) (by simpa [lin,t] using v) ?_
      intro _ f o
      rw [add,o _ List.mem_cons_self,b x f (fun _ j => o _ (List.mem_cons_of_mem _ j))];rfl
    refine ⟨pairAt r g::H,K,⟨v,q,c⟩,?_,by rw [cost,List.length_cons];omega⟩
    intro y t1;rcases List.mem_cons.mp t1 with rfl|m1
    · refine ⟨by rw [←Lens.linear];exact List.mem_cons_self,?_⟩
      intro _ f o;rw [add,b x f o,d t f o];rfl
    exact ⟨List.mem_cons_of_mem _ (z _ m1).1,(z _ m1).2⟩

theorem stripHigh (a : r = 0 ∨ r = 3) (p : Valid F) :
    ∃ H, containsAll (startPair F r) H ∧ primary (col r) ⊆ H.map val ++ startPair F r ∧
      H.length + 4 ≤ budgetPair F r := by
  obtain ⟨H,K,w,h,e⟩ := payPair a p.ok.1 (List.Subset.refl _)
  have u := windowPair a
  have k := rankPair (K:=K) a (fun _ m => (h _ (p.ok.2 _ ((Zones.zoneSeeds _ u.2.1).2.2 m))).2)
  refine ⟨H,w,?_,by omega⟩
  intro x m
  have b := (h _ (p.ok.2 _ ((Zones.zoneSeeds _ u.1).2.2 m))).1
  rwa [Lens.dest u.1 m] at b

end
end MC.Cut.Strip.Fold
