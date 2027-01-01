import PortalsBank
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

def litFee (F : List Gate) (r s t i : Nat) (g : Gate) :=
  privateAt F i g && alone F r s t i g

theorem Profile.lightRun (q : Profile F r s t D) (b : Bank F H r s t) (a : i ∈ positions)
    (v : ¬dark r s t i) (y : 0 :: stage H ⊆ I) (e : Loan F r s t i D I)
    (w : wellFormed G) (sub : G ⊆ F) :
    ∃ K : List Gate, containsAll I K ∧ K.length ≤ (G.filter (litFee F r s t i)).length ∧
      ∀ x ∈ wires G, usedAt F i x → approx F D r s t i (K.map val ++ I) x := by
  have base (x) (n : x ∈ stage F) : approx F D r s t i I x :=
    ⟨_,y (List.mem_cons_of_mem _ (b.pool.cover n)),Near.ident q.fault.sub _ _ _ _ _⟩
  induction G with
  | nil => exact ⟨[],True.intro,Nat.le_refl _,fun x m _ => base x ((stageInfo q.ok.fr).1 m)⟩
  | cons g G ih =>
    obtain ⟨⟨l,h⟩,w'⟩ := wf_cons.mp w
    obtain ⟨m,k⟩ := List.cons_subset.mp sub
    obtain ⟨K,u,d,f⟩ := ih w' k
    rw [List.filter_cons];split
    next paid =>
      have p := (Bool.and_eq_true_iff.mp paid).1
      obtain ⟨l1,r1⟩ := q.ok.closed _ m _ a (Bool.and_eq_true_iff.mp p).1
      obtain ⟨x,x1,x2⟩ := f _ l l1
      obtain ⟨z,z1,z2⟩ := f _ h r1
      refine ⟨(x,z)::K,⟨x1,z1,u⟩,Nat.succ_le_succ d,?_⟩
      intro j y t
      rcases List.mem_cons.mp y with rfl|y
      · exact ⟨val (x,z),List.mem_cons_self,Near.add q.fault.sub x2 z2⟩
      exact (f _ y t).more (fun _ v => List.mem_cons_of_mem _ v)
    next un =>
      refine ⟨K,u,d,?_⟩
      intro j z h
      rcases List.mem_cons.mp z with rfl|z
      · suffices approx F D r s t i I (val g) from this.more (fun _ n => List.mem_append_right _ n)
        by_cases n : val g ∈ stage F
        · exact base _ n
        by_cases o : claimed F r s t g
        · exact q.share b a v y e m h n o
        have l : val g ∈ box (stage F) i F := by
          apply Classical.byContradiction;intro k
          exact un (by simp [litFee,privateAt,h,k,alone,v,o])
        have d : dropHigh i := by
          apply Classical.byContradiction;intro j
          have zz := (boxInfo (stage F) i F).2.1
          rw [if_neg j] at zz;exact n (zz ▸ l)
        apply e _ (tailVal (List.mem_map_of_mem m)) h n d
        have j : i = 1 ∨ i = 4 := by simpa [dropHigh] using d
        rcases j with rfl|rfl
        · exact borrowed (i:=0) (.inl rfl) l h
        exact borrowed (i:=3) (.inr rfl) l h
      exact f _ z h

theorem appendRuns {K : List Gate} (w : containsAll I G)
    (z : containsAll (G.map val ++ I) K) : containsAll I (K ++ G) := by
  induction K with
  | nil => exact w
  | cons g K ih =>
    rw [List.cons_append];refine ⟨?_,?_,ih z.2.2⟩
    · simpa using z.1
    simpa using z.2.1

end
end MC.Cut.Strip.Portals
