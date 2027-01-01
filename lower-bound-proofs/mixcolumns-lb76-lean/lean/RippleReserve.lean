import RippleDirect
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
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
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

theorem outputFacts (s : i ∈ positions) :
    (primary (col i)).Nodup ∧ (primary (col i)).length = 4 ∧
    ∀ x ∈ primary (col i), ¬Pure x := by
  have h : ∀ j ∈ positions, (primary (col j)).Nodup ∧ (primary (col j)).length = 4 ∧
      ((primary (col j)).all fun x => 1 < weight x) := by native_decide
  obtain ⟨a,b,c⟩ := h i s
  exact ⟨a,b,fun x m n => Nat.not_lt_of_le (onlyOne n)
    (of_decide_eq_true (List.all_eq_true.mp c x m))⟩

def marked (i : Nat) (g : Gate) := (primary (col i)).contains (val g)

theorem required4 (p : Valid F) (s : r ∈ positions) :
    4 ≤ (F.filter (marked r)).length := by
  obtain ⟨a,b,c⟩ := outputFacts s
  rw [←b,←List.length_map (f:=val) (as:=F.filter (marked r))]
  apply subLen a
  intro x m
  have v := p.ok.2 x ((Zones.zoneSeeds _ s).2.2 m)
  obtain ⟨g,h,rfl⟩ := List.mem_map.mp ((List.mem_append.mp v).resolve_right
    fun e => c _ m (pureInputs _ e))
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨h,List.contains_iff_mem.mpr m⟩)

theorem soloUnit (p : Valid F) (s : Solo r) (f : affected F = [r]) (m : g ∈ F) :
    extraAt F g + (marked r g).toNat ≤ (privateAt F r g).toNat := by
  have len : extraAt F g ≤ 1 := by
    rw [←(allocated p m).1]
    have nd : (allocate F g).Nodup := by
      have d : (usesAt F g).Nodup := (show positions.Nodup by decide).filter _
      simp only [allocate];split
      · exact d.drop
      exact d.filter _
    apply rare nd
    have eq (i) (u : i ∈ allocate F g) : i = r := by
      obtain ⟨l,c⟩ := (allocated p m).2 i u
      rw [f,List.mem_singleton] at c
      exact s.alone _ (List.mem_filter.mp l).1 c
    intro i u j v;rw [eq i u,eq j v];omega
  have pos (t : 0 < extraAt F g) : privateAt F r g := by
    have l : 0 < (allocate F g).length := by rwa [(allocated p m).1]
    obtain ⟨i,u⟩ := List.exists_mem_of_length_pos l
    obtain ⟨v,b⟩ := (allocated p m).2 i u
    rw [f,List.mem_singleton] at b
    rw [←s.alone _ (List.mem_filter.mp v).1 b];exact (List.mem_filter.mp v).2
  by_cases n : marked r g
  · have k : val g ∈ primary (col r) := List.contains_iff_mem.mp n
    have np := (outputFacts s.mem).2.2 _ k
    have l : val g ∉ stage F := fun y => np ((stageInfo p.fr).2.2.1 _ y)
    have e := (List.mem_filter.mp (s.live m l (selected k)).2).2
    have only (i) (b : i ∈ usesAt F g) : i = r := by
      have a := (List.mem_filter.mp b).1
      by_cases d : block i = r
      · exact s.alone _ a d
      have y := withinBlock p a (Harbor.clean f a d) (tailVal (List.mem_map_of_mem m)) l (used b)
      have z := Flow.overlap s.mem a (by rw [s.id];exact Ne.symm d) y
      rw [dest s.mem k] at z
      exact (np (singleOK z)).elim
    have b : (usesAt F g).length ≤ 1 := by
      apply rare ((show positions.Nodup by decide).filter _)
      intro i u j v;rw [only i u,only j v];omega
    rw [extraAt,weightAt,retained,if_neg l,e,n];simp;omega
  by_cases v : 0 < extraAt F g
  · simpa [pos v,n] using len
  simp [Nat.eq_zero_of_not_pos v,n]

theorem reserve (p : Valid F) (s : Solo r) (f : affected F = [r]) :
    repeats F + 4 ≤ Routes.size F r := by
  have h (G : List Gate) (y : G ⊆ F) :
      (G.map (extraAt F)).sum + (G.filter (marked r)).length ≤ (G.filter (privateAt F r)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      obtain ⟨m,v⟩ := List.cons_subset.mp y
      have u := soloUnit p s f m
      have := ih v
      rw [List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
      cases h : marked r g <;> cases l : privateAt F r g <;> simp [h,l] at u ⊢ <;> omega
  exact Nat.le_trans (Nat.add_le_add_left (required4 p s.mem) _) (h _ (List.Subset.refl _))

theorem solo78 (p : Valid F) (s : r ∈ singles) (f : affected F = [r]) :
    78 ≤ F.length := by
  have := reserve p (onePosition s) f
  have := soloCharge p s
  have := Routes.balance F
  omega

end
end MC.Cut.Strip.Ripple
