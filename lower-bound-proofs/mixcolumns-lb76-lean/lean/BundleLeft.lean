import BundleCore
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}
open MC.Innovations (sums)
def base (F : Plan) := F.root.filter fun g => (stage F.root).contains (val g)
def start0 (F : Plan) : List Gate := (1,1) :: base F
def headRun (F : Plan) := F.run 0 ++ start0 F

theorem inBase {T : List Gate} (m : x ∈ wires T) (h : x ∈ stage F.root) :
    x ∈ wires (T.filter fun g => (stage F.root).contains (val g)) := by
  rcases List.mem_append.mp m with v|v
  · obtain ⟨g,q,rfl⟩ := List.mem_map.mp v
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨q,List.contains_iff_mem.mpr h⟩)))
  exact List.mem_append.mpr (.inr v)

theorem baseOK (p : Valid F) : wellFormed (base F) := by
  suffices ∀ G : List Gate, G ⊆ F.root → wellFormed G →
      wellFormed (G.filter fun g => (stage F.root).contains (val g)) from
    this F.root (List.Subset.refl _) p.wf
  intro G
  induction G with
  | nil => exact fun _ _ => rfl
  | cons g G ih =>
    intro s w
    obtain ⟨u,v⟩ := List.cons_subset.mp s
    obtain ⟨⟨a,b⟩,c⟩ := wf_cons.mp w
    rw [List.filter_cons];split
    next h =>
      obtain ⟨d,e⟩ := (stageInfo p.fr).2.2.2.1 g u (List.contains_iff_mem.mp h)
      exact wf_cons.mpr ⟨⟨inBase a d,inBase b e⟩,ih v c⟩
    exact ih v c

theorem graft (w : wellFormed H) (r : containsAll (wires H) G) : wellFormed (G ++ H) := by
  induction G with
  | nil => exact w
  | cons g G ih =>
    rw [List.cons_append]
    apply wf_cons.mpr
    rw [show wires (G ++ H) = G.map val ++ wires H by simp [wires]]
    exact ⟨⟨r.1,r.2.1⟩,ih r.2.2⟩

theorem headOK (p : Valid F) : wellFormed (headRun F) ∧
    supply F 1 ⊆ wires (headRun F) ∧ goals ⊆ wires (headRun F) := by
  have b : (1:Mask) ∈ wires (base F) := List.mem_append.mpr (.inr (by decide))
  have w : wellFormed (start0 F) := wf_cons.mpr ⟨⟨b,b⟩,baseOK p⟩
  have u : (0:Mask)::stage F.root ⊆ wires (start0 F) := by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (inBase ((stageInfo p.fr).2.1 m) m)
  obtain ⟨r,o⟩ := simpleRun p (i:=0) (by decide) (by decide)
  have s : (F.run 0).map val ++ (0::stage F.root) ⊆ wires (headRun F) := by
    rw [headRun,wires,List.map_append,List.append_assoc]
    exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun v => u v))
  refine ⟨graft w (monoRun r u),?_,fun _ m => s (o m)⟩
  intro x m
  apply s
  rcases prevStock F (by decide) m with rfl|h
  · exact List.mem_append.mpr (.inr List.mem_cons_self)
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun v => List.mem_cons_of_mem _ v))

theorem headCap (p : Valid F) :
    area (wires (headRun F)) (headRun F) + L Kind.step (W F 7) ≤ 10 + toll F 0 := by
  have b : area (wires (headRun F)) (headRun F) ≤ Joint.paid F.root 0 + size F 0 := by
    let z := region (wires (headRun F))
    have d : z (1,1) = false := by simp [z,region,val,Joint.low]
    have h : (base F).filter z = F.root.filter (Joint.used (stage F.root) 0) := by
      rw [base,List.filter_filter]
      apply List.filter_congr
      intro g m
      by_cases t : val g ∈ stage F.root
      · have v : val g ∈ wires (headRun F) := by
          refine List.mem_append.mpr (.inl (List.mem_map_of_mem ?_))
          exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr t⟩)))
        simp [z,region,v,Joint.low,Joint.used,t]
      simp [Joint.used,t]
    change ((F.run 0 ++ ((1,1)::base F)).filter z).length ≤ _ + _
    rw [List.filter_append,List.filter_cons,d,if_neg (by decide),h,List.length_append]
    have := List.length_filter_le z (F.run 0)
    unfold Joint.paid size;omega
  have l := pricePaid p.fr (i:=0) (by decide)
  rw [toll,Joint.margin,delta,show billAt 0 = 14 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 0 = 7 by decide,W];omega

theorem hasBasis (p : Valid F) (s : delta F 1 = 0) : spans (diagIn (wires (headRun F))) := by
  let J := stage F.root ++ carry F 1
  have a : spans (diagIn J) := by
    apply forceBasis (stageInfo p.fr).2.2.1 (permits F (i:=1) (by decide))
      (p.ready 1 (by decide)) (p.out 1 (by decide))
    rw [delta,feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero,
      show billAt 1 = 14 by decide,size] at s
    omega
  have v : diagIn J ⊆ diagIn (wires (headRun F)) := by
    intro x m
    obtain ⟨k,d⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨k,List.contains_iff_mem.mpr
      ((headOK p).2.1 (List.mem_cons_of_mem _ (List.contains_iff_mem.mp d)))⟩
  have mo : ∀ A B : Word, A ⊆ B → sums A ⊆ sums B := by
    intro A B
    induction A with
    | nil => intro _ x m;simp [Innovations.sums] at m;rw [m];exact Innovations.zero _
    | cons x A ih =>
      intro h y m
      obtain ⟨d,u⟩ := List.cons_subset.mp h
      rw [Innovations.sums] at m
      rcases List.mem_append.mp m with b|b
      · exact ih u b
      obtain ⟨_,t,rfl⟩ := List.mem_map.mp b
      exact Innovations.add (memberSum d) (ih u t)
  apply List.all_eq_true.mpr
  intro x m
  exact List.contains_iff_mem.mpr (mo _ _ (List.map_subset high v)
    (List.contains_iff_mem.mp (List.all_eq_true.mp a _ m)))


theorem leftBill (p : Valid F) (b : delta F 1 ≤ 1) (t : delta F 1 = 0 ∨ near F 1) :
    2 + L Kind.step (W F 7) ≤ toll F 0 + delta F 1 := by
  obtain ⟨w,s,o⟩ := headOK p
  have c : Sealed (wires (headRun F)) (headRun F) := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  have a := headCap p
  by_cases k : delta F 1 = 0
  · have i := Twelve.twelve w c (List.Subset.refl _) o (hasBasis p k)
    omega
  have l := Right.firstCap (stage F.root) 1 (.inl rfl) (size F 1) b
  have i := Right.takes11 w c (List.Subset.refl _) o (stageInfo p.fr).2.2.1
    (permits F (i:=1) (by decide)) (fun _ v _ => .inr (s v)) (t.resolve_left k)
    (p.ready 1 (by decide)) (p.out 1 (by decide)) l
  omega

end
end MC.Cut.Strip.Bundle
