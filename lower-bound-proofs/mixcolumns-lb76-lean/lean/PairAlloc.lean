import PairEdit
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor
theorem Rewrite.given (e : Rewrite F X Y ρ) (b : Build F P) (u : x ∈ stage F) :
    Have F P x (ρ x) := by
  rw [e.stable _ u];exact .base (List.mem_cons_of_mem _ (b.cover u))

theorem Rewrite.next (q : Duo F X Y w) (e : Rewrite F X Y ρ) (b : Build F P) (m : g ∈ F)
    (n : val g ∉ stage F)
    (l : Have F P g.1 (ρ g.1)) (h : Have F P g.2 (ρ g.2)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (ρ (val g)) ∧
      Bundle.totalCost Q + (if skip F X Y g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have p := q.p
  have a (x) (k : Have F P x (ρ x)) (d : ∀ i ∈ positions, usedAt F i (val g) → usedAt F i x) :
      Have F P (val g) (arg F X Y ρ g x) := by
    unfold arg;split
    · exact .base List.mem_cons_self
    exact k.sub d
  have u := a _ l fun _ s v => (p.closed _ m _ s v).1
  have v := a _ h fun _ s v => (p.closed _ m _ s v).2
  have eq := e.rule _ m n

  by_cases o : skip F X Y g
  · refine ⟨P,b,stays _,?_,by simp [o]⟩
    rw [eq,combine]
    split
    · exact .base (List.mem_cons_of_mem _ (b.cover q.ax))
    next d =>
      rcases (of_decide_eq_true o).2.resolve_left d with k|k
      · simpa [arg,if_pos k,BitVec.zero_xor] using v
      simpa [arg,if_pos k,BitVec.xor_zero] using u
  have neq : val g ≠ X ^^^ Y := fun t => o (decide_eq_true ⟨n,.inl t⟩)
  have f := e.fits q (tailVal (List.mem_map_of_mem m)) n neq
  rw [eq,combine,if_neg neq] at f ⊢
  obtain ⟨Q,w,z,c,t⟩ := b.step u v f
  exact ⟨Q,w,z,c,by rw [if_neg o,Nat.add_zero];exact t⟩

theorem Rewrite.prefix (q : Duo F X Y w) (e : Rewrite F X Y ρ) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ P, Build F P ∧ (∀ x ∈ wires G, Have F P x (ρ x)) ∧
    Bundle.totalCost P + (G.filter (skip F X Y)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ kept F + G.length := by
  induction G with
  | nil =>
    obtain ⟨P,b,z⟩ := beginBuild q.p
    exact ⟨P,b,fun _ m => e.given b ((stageInfo q.p.fr).1 m),z⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨P,b,a,d⟩ := ih o s
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬skip F X Y g := by simp [skip,n]
      refine ⟨P,b,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact e.given b n
        exact a _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c,h,k,z⟩ := e.next q b m n (a _ u) (a _ v)
    refine ⟨Q,c,?_,?_⟩
    · intro x f;rcases List.mem_cons.mp f with rfl|f
      · exact k
      exact (a _ f).more h
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at z ⊢ <;> omega

theorem Rewrite.allocation (q : Duo F X Y w) (e : Rewrite F X Y ρ) :
    ∃ P, Build F P ∧ (∀ x ∈ wires F, Have F P x (ρ x)) ∧
    Bundle.totalCost P + saved F X Y ≤ F.length := by
  obtain ⟨P,b,w,h⟩ := e.prefix q q.p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost P + saved F X Y + kept F ≤ kept F + F.length at h
  exact ⟨P,b,w,by omega⟩

end
end MC.Cut.Strip.RankEdit.Pair
