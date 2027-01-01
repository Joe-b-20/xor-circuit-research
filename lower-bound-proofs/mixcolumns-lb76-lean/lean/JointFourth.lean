import JointImage
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def outside (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  if low (val g) = 0 then spare F tag g else 0
def spare3 (F : List Gate) (tag : Gate → Mask) := (F.map (outside F tag)).sum

theorem outsidePaid (z : spare3 F tag = 0) (m : g ∈ F) (l : low (val g) = 0)
    (n : val g ∉ stage F) : ∃ j, j ∈ sites F tag g := by
  have a : outside F tag g ≤ spare3 F tag := by
    suffices ∀ L : List Gate, g ∈ L → outside F tag g ≤ (L.map (outside F tag)).sum from this _ m
    intro L
    induction L with
    | nil => simp
    | cons h L ih =>
      intro k
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp k with rfl|b
      · omega
      have := ih b;omega
  rw [z,outside,if_pos l,spare,load,retained,if_neg n] at a
  cases h : sites F tag g with
  | nil => simp [h] at a
  | cons y L => exact ⟨y,List.mem_cons_self⟩

theorem fourth (x : Mask) (u : residue 4 x = 0) (t : x &&& stripe 4 = 0) (n : x ≠ 0) :
    image x ∈ both ∧ image x ≠ 0 ∧ high (image x) = high x ∧
    low x = 0 ∧ x &&& stripe 3 ≠ 0 ∧ nib 7 x ≠ 0 := by
  simp only [both,List.mem_cons,List.not_mem_nil,or_false]
  unfold residue diagWord prev image high low nib stripe at *
  bv_decide

theorem sharedInImage (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag)
    (z : spare3 F tag = 0) (u : residue 4 x = 0) (m : x ∈ box (stage F) 4 F) (n : x ≠ 0) :
    image x ∈ both ∧ high (image x) = high x ∧ x ∈ wires F ∧ mark F tag 3 x ∧ image x ≠ 0 ∨
    high x = 0 := by
  have zero (e : x ∈ stage F) : high x = 0 := by
    by_cases a : nib 7 x = 0
    · simpa [high] using extract 7 (by decide) x 0 (a.trans (nib0 7).symm)
    have h := highOnly 4 x ((stageInfo p.fr).2.2.1 _ e 7 (by decide) a) (.inr rfl)
    exact (n (h.symm.trans u)).elim
  obtain ⟨_,d,o⟩ := boxInfo (stage F) 4 F
  rw [if_pos (by decide)] at d
  rcases d x m with b|b
  · exact .inr (zero b)
  rw [(freeAt (j:=4) (.inr rfl)).2.1] at b
  obtain ⟨a,b1,b2,l,q,_⟩ := fourth x u b n
  by_cases r : x ∈ stage F
  · exact .inr (zero r)
  obtain ⟨g,v,rfl,_⟩ := (o x m).resolve_left r
  obtain ⟨j,t⟩ := outsidePaid z v l r
  have e := routed3 p c m v q t
  subst j
  have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp t).2).1).2
  refine .inl ⟨a,b2,tailVal (List.mem_map_of_mem v),?_,b1⟩
  rw [mark,gatePort _ p.fr tag v]
  exact unpack k (by decide)

theorem needFour (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag) (z : spare3 F tag = 0)
    (s : surplus F tag 4 = 0) {A : List Gate}
    (run : ∀ x ∈ wires F, mark F tag 3 x → image x ≠ 0 → image x ∈ wires A) :
    spans (diagIn (wires A)) := by
  obtain ⟨a,_,_,r,_⟩ := stageInfo p.fr
  let J := box (stage F) 4 F
  obtain ⟨Q,w,o,v⟩ := usableForward p rfl (a.trans (boxInfo _ 4 F).1)
    (sealBox p.fr r 4) (j:=4) (by decide)
  have k : portion J tag F 4 ≤ volume F tag 4 + saving J F tag 4 :=
    partitionEach (pay J tag 4) (saved J F tag 4) F
  have permit : Permits (0::stage F) (0::J) 4 := by
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inl List.mem_cons_self
    exact (y _ t).imp_left fun b => List.mem_cons_of_mem _ b
  obtain ⟨C,E,f,_,t⟩ := factor w o
  obtain ⟨W,b,h⟩ := eliminate (j:=4) (.inr rfl) (Back.purePlus p.fr) permit f
  rw [show (col 4).length = 4 by rfl] at t
  have y : feeAt (stage F) 4 = L Kind.first (book 4 (stage F)) := by
    rw [feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero]
  rw [surplus,y,show billAt 4 = 14 by decide] at s
  rw [Back.bookUnit] at h
  unfold J at k
  have e : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  have u := rowSpan (j:=4) (.inr rfl) f.mat (stripe 7) ((diagIn (wires A)).map high) (by
    intro x m
    have d : residue 4 x = 0 := by simpa [e,Innovations.sums] using b x m
    by_cases l : x = 0
    · simp [l];exact Innovations.zero _
    rcases sharedInImage p c z d ((List.mem_cons.mp (f.src m)).resolve_left l) l with
      ⟨o1,o2,o3,o4,o5⟩|o1
    · exact memberSum (List.mem_map.mpr ⟨image x,List.mem_filter.mpr ⟨o1,
        List.contains_iff_mem.mpr (run _ o3 o4 o5)⟩,o2⟩)
    rw [show x &&& stripe 7 = 0 from o1];exact Innovations.zero _)
  have eq : (primary (col 1)).map high = (primary (col 4)).map high := by native_decide
  apply List.all_eq_true.mpr
  intro x d
  have y1 : high x ∈ (primary (col 4)).map high := eq ▸ List.mem_map_of_mem d
  obtain ⟨a1,a2,a3⟩ := List.mem_map.mp y1
  exact List.contains_iff_mem.mpr (a3 ▸ (show high a1 ∈ _ from u _ a2))

theorem eleven3 (p : Forward F (F.map tag)) (c : ¬Obstruction34 F tag) (z : spare3 F tag = 0)
    (s : surplus F tag 4 = 0) : 11 ≤ (F.filter (work F tag)).length := by
  obtain ⟨A,w,r,u,b⟩ := replay p (quiet3 c) (List.Subset.refl _) p.ok.1
  have q := needFour p c z s u
  have l : goals ⊆ wires A := by
    have f : goals = (primary (col 3)).map image ∧
        (primary (col 3)).all (fun x => image x != 0) := by native_decide
    rw [f.1]
    intro x m
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,h⟩ := marked3 p (quiet3 c) d
    exact u _ k h (bne_iff_ne.mp (List.all_eq_true.mp f.2 _ d))
  have v : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  have a := counted w r v (List.Subset.refl _) l q
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at a;omega
#print axioms MC.Cut.Strip.Joint.eleven3
end MC.Cut.Strip.Joint
