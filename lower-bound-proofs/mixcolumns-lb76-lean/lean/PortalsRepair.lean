import PortalsRun
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}

theorem fixList (L : Word) (w : ∀ x ∈ L, approx F D r s t i I x)
    (a : ∀ x, D x → x ∈ I) :
    ∃ K : List Gate, containsAll I K ∧ K.length = L.length ∧ L ⊆ K.map val := by
  induction L with
  | nil => exact ⟨[],True.intro,rfl,List.Subset.refl _⟩
  | cons x L ih =>
    obtain ⟨y,h,v⟩ := w x List.mem_cons_self
    obtain ⟨K,u,n,m⟩ := ih (fun z o => w z (List.mem_cons_of_mem _ o))
    refine ⟨(y,x ^^^ y)::K,⟨List.mem_append_right _ h,List.mem_append_right _ (a _ v.1),u⟩,
      congrArg Nat.succ n,?_⟩
    rw [List.map_cons,show val (y,x ^^^ y) = x from by unfold val;dsimp;bv_decide]
    exact List.cons_subset.mpr ⟨List.mem_cons_self,fun _ e => List.mem_cons_of_mem _ (m e)⟩

theorem Profile.repair (q : Profile F r s t D) (a : i ∈ positions) (y : 0 :: stage F ⊆ I)
    (w : ∀ x ∈ primary (col i), approx F D r s t i I x) :
    ∃ K : List Gate, containsAll I K ∧ K.length ≤ allowance F r s t i ∧ primary (col i) ⊆ K.map val ++ I := by
  by_cases l : openTo F r s t i
  · have h : ∃ G : List Gate, containsAll I G ∧ G.length ≤ (if s=t then 0 else 1) ∧
        ∀ x, D x → x ∈ G.map val ++ I := by
      rcases q.fault.cheap with ⟨_,h⟩|⟨n,g,b,c,h⟩
      · refine ⟨[],True.intro,Nat.zero_le _,?_⟩
        intro x m
        by_cases nx : x = 0
        · subst x;exact y List.mem_cons_self
        exact y (List.mem_cons_of_mem _ (h _ m nx))
      refine ⟨[g],⟨y (List.mem_cons_of_mem _ b),y (List.mem_cons_of_mem _ c),True.intro⟩,
        by simp [n],?_⟩
      intro x m
      by_cases nx : x = 0
      · subst x;exact List.mem_append_right _ (y List.mem_cons_self)
      rw [h _ m nx];exact List.mem_cons_self
    obtain ⟨G,j,u,h⟩ := h
    obtain ⟨K,v,z,k⟩ := fixList (primary (col i)) (fun x e => (w x e).more
      (fun _ d => List.mem_append_right _ d)) h
    refine ⟨K ++ G,appendRuns j v,?_,?_⟩
    · have b : (primary (col i)).length = 4 :=
        (show ∀ j ∈ positions, (primary (col j)).length = 4 by native_decide) _ a
      rw [allowance,if_pos l,List.length_append,z,b];omega
    intro x m;rw [List.map_append];exact List.mem_append_left _
      (List.mem_append_left _ (k m))
  refine ⟨[],True.intro,Nat.zero_le _,?_⟩
  intro x m
  obtain ⟨z,f,u⟩ := w x m
  have h : x = z := Classical.byContradiction fun e => l (u.2 e)
  exact h.symm ▸ f

def rate (F H : List Gate) (r s t i : Nat) :=
  rates F (tax F H (shade r s t)) i + rates F (alone F r s t) i + allowance F r s t i

structure Made (F H : List Gate) (r s t : Nat) (D : Mask → Prop)
    (i : Nat) (I : Word) (G : List Gate) : Prop where
  ready : containsAll I G
  out : primary (col i) ⊆ G.map val ++ I
  price : G.length ≤ rate F H r s t i
  held : ∀ x ∈ wires F, usedAt F i x → x ∉ stage F →
    if dark r s t i then seeAt i x ∈ G.map val ++ I else approx F D r s t i (G.map val ++ I) x

theorem Profile.lit (q : Profile F r s t D) (b : Bank F H r s t) (a : i ∈ positions)
    (v : ¬dark r s t i) (y : 0 :: stage H ⊆ I) (e : Loan F r s t i D I) :
    ∃ K, Made F H r s t D i I K := by
  obtain ⟨G,w,h,z⟩ := q.lightRun b a v y e q.ok.ok.1 (List.Subset.refl _)
  have k : 0 :: stage F ⊆ G.map val ++ I := by
    intro x m
    exact List.mem_append_right _ (y (List.mem_cons.mpr
      ((List.mem_cons.mp m).imp_right (fun t => b.pool.cover t))))
  obtain ⟨K,u,d,l⟩ := q.repair a k (fun x m =>
    z _ (q.ok.ok.2 _ ((Zones.zoneSeeds _ a).2.2 m)) (selected m))
  refine ⟨K ++ G,appendRuns w u,by simpa using l,?_,?_⟩
  · change G.length ≤ rates F (alone F r s t) i at h
    rw [List.length_append,rate];omega
  intro x m t _
  rw [if_neg v,List.map_append,List.append_assoc]
  exact (z x m t).more (fun _ m => List.mem_append_right _ m)

end
end MC.Cut.Strip.Portals
