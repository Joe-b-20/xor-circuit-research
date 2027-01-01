import SupplyCost
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G F : List Gate} {x : Mask} {i : Nat}
noncomputable section
open Classical

def store3 (F : List Gate) := 0::(inputs ++ ((stage F).filter fun x => x &&& stripe 3 == 0))
def keepAt3 (F : List Gate) (g : Gate) := keep3 F g || privateAt F 3 g
def circuit3 (F : List Gate) := F.filter (keepAt3 F)
def available3 (F : List Gate) := (circuit3 F).map val ++ store3 F

theorem included3 (p : Valid F) : store3 F ⊆ (0:Mask)::stage F := by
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

theorem narrowStep : ∀ d : Dict, L Kind.step d = 0 → Right.narrow d := by native_decide

theorem few (p : Valid F) (z : L Kind.step (W F i) = 0) : Supply.small (store3 F) i := by
  apply Supply.limited (narrowStep _ z)
  intro x m
  have y := booked i (included3 p m)
  rw [Back.bookUnit] at y
  exact y

theorem from3 (_p : Valid F) (_s : G ⊆ F) (m : x ∈ wires G) (t : usedAt F 3 x ∨ x ∈ stage F) :
    x ∈ (G.filter (keepAt3 F)).map val ++ store3 F := by
  rcases List.mem_append.mp m with v|v
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp v
    by_cases j : val g ∈ stage F
    · by_cases a : val g &&& stripe 3 = 0
      · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr
          (List.mem_filter.mpr ⟨j,beq_iff_eq.mpr a⟩)))))
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨h,Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr
          ⟨List.contains_iff_mem.mpr j,bne_iff_ne.mpr a⟩))⟩)))
    have a := (boxInfo (stage F) 3 F).2.1
    rw [if_neg (by decide)] at a
    have v := t.resolve_right j
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨h,Bool.or_eq_true_iff.mpr (.inr (by simp [privateAt,a,v,j]))⟩)))
  exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl v))))

theorem run3 (p : Valid F) :
    containsAll (store3 F) (circuit3 F) ∧ primary (col 3) ⊆ available3 F := by
  constructor
  · suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
        containsAll (store3 F) (G.filter (keepAt3 F)) from this _ (List.Subset.refl _) p.ok.1
    intro G
    induction G with
    | nil => exact fun _ _ => True.intro
    | cons g G ih =>
      intro s w
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      obtain ⟨⟨l,r⟩,c⟩ := wf_cons.mp w
      rw [List.filter_cons];split
      next h =>
        refine ⟨from3 p b l ?_,from3 p b r ?_,ih b c⟩
        all_goals
          rcases Bool.or_eq_true_iff.mp h with v|v
          · have y := (stageInfo p.fr).2.2.2.1 g a (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp v).1)
            right;first | exact y.1 | exact y.2
          have y := p.closed _ a 3 (by decide) (Bool.and_eq_true_iff.mp v).1
          left;first | exact y.1 | exact y.2
      exact ih b c
  intro x m
  obtain ⟨k,l⟩ := output3 p m
  exact from3 p (List.Subset.refl _) k (.inl l)

theorem len3 (p : Valid F) :
    (circuit3 F).length + L Kind.step (W F 2) ≤ 13 + toll F 3 := by
  have n : (circuit3 F).length ≤ area3 F + size F 3 := by
    unfold circuit3 area3 size
    let S := F
    suffices ∀ G : List Gate, (G.filter (keepAt3 S)).length ≤
        (G.filter (keep3 S)).length + (G.filter (privateAt S 3)).length from this _
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      simp only [List.filter_cons,keepAt3,Bool.or_eq_true] at *
      cases a : keep3 S g <;> cases b : privateAt S 3 g <;> simp only [Bool.false_eq_true,or_true,true_or,or_self,if_pos,if_neg,not_false_eq_true,List.length_cons] <;> omega
  have l := pricePaid p.fr (i:=3) (by decide)
  change (circuit3 F).length ≤ Joint.paid F 3 + size F 3 at n
  rw [toll,Joint.margin,delta,show billAt 3 = 17 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 3 = 2 by decide,W];omega

theorem purchase4 (p : Valid F) (m : delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4) :
    Supply.canPay (available3 F) (delta F 4) := by
  obtain ⟨Q,w,o,k⟩ := insideRun p (j:=4) (by decide)
  refine Supply.purchase w o (stageInfo p.fr).2.2.1 ?_
    (List.mem_append.mpr (.inr List.mem_cons_self)) ?_ ?_ m
  · intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inr (by simp)
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    exact y _ (List.mem_filter.mp t).1
  · intro x v _
    rcases List.mem_cons.mp v with rfl|v
    · exact List.mem_append.mpr (.inr List.mem_cons_self)
    obtain ⟨b,y⟩ := List.mem_filter.mp v
    refine from3 p (List.Subset.refl _) ?_ (.inl (borrowed (i:=3) (.inr rfl) b y))
    rcases (boxInfo (stage F) 4 F).2.2 _ b with h|⟨g,h,rfl,_⟩
    · exact (stageInfo p.fr).2.1 h
    exact tailVal (List.mem_map_of_mem h)
  rw [delta,show billAt 4 = 14 by decide,feeAt,if_pos (by decide),if_pos (by decide),
    (budgets _).2.2.1,Nat.add_zero,k]
  omega

theorem sharpMiddle (p : Valid F) (m : delta F 4 = 0 ∨ delta F 4 = 1 ∧ near F 4)
    (h : L Kind.step (W F 7) = 0) : 3 ≤ toll F 3 + delta F 4 := by
  by_cases a : L Kind.step (W F 2) = 0
  · obtain ⟨w,o⟩ := run3 p
    have y := Supply.joint w o (basic3 p) (few p h) (few p a) (purchase4 p m)
    have i := len3 p
    omega
  have j := triple p
  have e := rightBill p (by omega) (by rcases m with d|d;exact .inl d;exact .inr d.2)
  omega
#print axioms sharpMiddle
end
end MC.Cut.Strip.Routes
