import BundleCore
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}
def store3 (F : Plan) := Routes.store3 F.root
def circuit3 (F : Plan) := F.run 3 ++ F.root.filter (keep3 F.root)
def available3 (F : Plan) := (circuit3 F).map val ++ store3 F
theorem included3 (p : Valid F) : store3 F ⊆ (0:Mask)::stage F.root := by
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  refine List.mem_cons_of_mem _ ?_
  rcases List.mem_append.mp m with m|m
  · exact (stageInfo p.fr).1 m
  exact (List.mem_filter.mp m).1

theorem basic3 (p : Valid F) : Supply.basic (store3 F) := by
  refine ⟨fun _ t => Back.purePlus p.fr _ (included3 p t),?_⟩
  have c : ∀ i ∈ [3,11,19,27], ∀ x ∈ inputs, x.getLsbD i → x = unit i := by
    have l : [3,11,19,27].all (fun i => inputs.all fun x => !(x.getLsbD i) || (x == unit i)) := by native_decide
    intro i m x h e
    have u := List.all_eq_true.mp (List.all_eq_true.mp l i m) x h
    simpa only [e,Bool.not_true,Bool.false_or,beq_iff_eq] using u
  intro i m x q e
  rcases List.mem_cons.mp q with rfl|q
  · simp at e
  rcases List.mem_append.mp q with h|h
  · exact c i m _ h e
  have b := beq_iff_eq.mp (List.mem_filter.mp h).2
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  have j : ∀ n ∈ [3,11,19,27], ∀ y : Mask, y &&& stripe 3 = 0 → y.getLsbD n → False := by
    intro n u y a t
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl|rfl <;> unfold stripe at a <;> bv_decide
  exact (j i (by simpa using m) _ b e).elim


theorem seed3 (p : Valid F) :
    containsAll (store3 F) (F.root.filter (keep3 F.root)) ∧
    (0:Mask)::stage F.root ⊆ (F.root.filter (keep3 F.root)).map val ++ store3 F := by
  have mem (T : List Gate) (x : Mask) (m : x ∈ wires T) (h : x ∈ stage F.root) :
      x ∈ (T.filter (keep3 F.root)).map val ++ store3 F := by
    rcases List.mem_append.mp m with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      by_cases a : val g &&& stripe 3 = 0
      · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr
          (List.mem_filter.mpr ⟨h,beq_iff_eq.mpr a⟩)))))
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨u,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr h,bne_iff_ne.mpr a⟩⟩)))
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl m))))
  constructor
  · suffices ∀ T : List Gate, T ⊆ F.root → wellFormed T →
        containsAll (store3 F) (T.filter (keep3 F.root)) from this _ (List.Subset.refl _) p.wf
    intro T
    induction T with
    | nil => exact fun _ _ => True.intro
    | cons g T ih =>
      intro s w
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      obtain ⟨⟨l,r⟩,c⟩ := wf_cons.mp w
      rw [List.filter_cons];split
      next h =>
        obtain ⟨d,e⟩ := (stageInfo p.fr).2.2.2.1 g a (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp h).1)
        exact ⟨mem _ _ l d,mem _ _ r e,ih b c⟩
      exact ih b c
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_append.mpr (.inr List.mem_cons_self)
  exact mem _ x ((stageInfo p.fr).2.1 m) m

theorem transfer3 (p : Valid F) :
    (F.run 3).map val ++ (0::stage F.root) ⊆ available3 F := by
  rw [available3,circuit3,List.map_append,List.append_assoc]
  exact fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun t => (seed3 p).2 t))

theorem run3 (p : Valid F) :
    containsAll (store3 F) (circuit3 F) ∧ primary (col 3) ⊆ available3 F := by
  obtain ⟨w,o⟩ := simpleRun p (i:=3) (by decide) (by decide)
  exact ⟨Supply.appendRun (seed3 p).1 (monoRun w (seed3 p).2),fun _ m => transfer3 p (o m)⟩

theorem len3 (p : Valid F) :
    (circuit3 F).length + L Kind.step (W F 2) ≤ 13 + toll F 3 := by
  have n : (circuit3 F).length = Joint.paid F.root 3 + size F 3 := by
    rw [circuit3,List.length_append,Nat.add_comm];rfl
  have l := pricePaid p.fr (i:=3) (by decide)
  rw [toll,Joint.margin,delta,show billAt 3 = 17 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 3 = 2 by decide,W];omega

theorem take4 (p : Valid F) (x) (m : x ∈ supply F 4) (_ : nib 4 x = 0) : x ∈ available3 F := by
  apply transfer3 p
  rcases prevStock F (by decide) m with rfl|h
  · exact List.mem_append.mpr (.inr List.mem_cons_self)
  exact List.mem_append.mpr ((List.mem_append.mp h).imp_right (fun v => List.mem_cons_of_mem _ v))

theorem cap4 (F : Plan) : L Kind.first (book 4 (stage F.root)) + (F.run 4).length ≤ 10+delta F 4 := by
  rw [delta,feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero,
    show billAt 4 = 14 by decide,size];omega

theorem getOffer (p : Valid F) (m : delta F 4 ≤ 1 ∨ delta F 4 = 2 ∧ near F 4) :
    Supply.offer (available3 F) (delta F 4) :=
  Supply.offerFrom (p.ready 4 (by decide)) (p.out 4 (by decide)) (stageInfo p.fr).2.2.1
    (permits F (by decide)) (take4 p) (cap4 F) m

theorem purchase4 (p : Valid F) (m : delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4) :
    Supply.canPay (available3 F) (delta F 4) :=
  Supply.purchase (p.ready 4 (by decide)) (p.out 4 (by decide)) (stageInfo p.fr).2.2.1
    (permits F (by decide)) (List.mem_append.mpr (.inr List.mem_cons_self)) (take4 p) (cap4 F) m

theorem few (p : Valid F) (z : L Kind.step (W F i) = 0) : Supply.small (store3 F) i := by
  apply Supply.limited (Routes.narrowStep _ z)
  intro x m
  have y := booked i (included3 p m)
  rw [Back.bookUnit] at y
  exact y

theorem basicBill (p : Valid F) :
    13 ≤ (circuit3 F).length ∧ L Kind.step (W F 2) ≤ toll F 3 := by
  obtain ⟨w,o⟩ := run3 p
  have x := Supply.thirteen w o (basic3 p)
  have := len3 p
  exact ⟨x,by omega⟩


end
end MC.Cut.Strip.Bundle
