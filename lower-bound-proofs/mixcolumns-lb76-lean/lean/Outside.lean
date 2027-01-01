import Physical
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

variable {C D : List Nat}

def active (k : Nat) (g : Gate) := val g &&& stripe k != 0

/-- All work carrying a bit in a stripe outside the selected windows is
additional, except the part already billed to that stripe in the stage. -/
theorem outsideStripe (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (z : ∀ i ∈ C, Lens.window i &&& stripe k = 0) :
    kept F + (C.map (Routes.size F)).sum + (F.filter (active k)).length ≤
      F.length + Joint.paid F k := by
  let P := fun g => active k g && !(stage F).contains (val g)
  have b := separate p s n c P (by
    intro g m y
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp y
    have o : val g ∉ stage F := by simpa using v
    rintro (w|⟨i,a,q⟩)
    · exact o w
    have t := Lens.withinBlock p (s a) (c i a) (tailVal (List.mem_map_of_mem (f:=val) m)) (Lens.nonstage (List.mem_filter.mpr ⟨s a,q⟩)) (Bool.and_eq_true_iff.mp q).1
    have j := z _ a
    unfold seeAt at t
    exact bne_iff_ne.mp u (by bv_decide))
  have r : ∀ G : List Gate, (G.filter (active k)).length =
      (G.filter P).length + (G.filter (Joint.used (stage F) k)).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      unfold P Joint.used active at ih ⊢
      cases (stage F).contains (val g) <;> cases (val g &&& stripe k != 0) <;> simp only [Bool.not_false,Bool.not_true,Bool.and_false,Bool.and_true,if_true,Bool.false_eq_true,if_false,List.length_cons] <;> omega
  rw [r]
  unfold Joint.paid; omega

theorem planSize (F : List Gate) (C : List Nat) :
    (C.map (Bundle.size (Lens.plan F))).sum ≤ (C.map (Routes.size F)).sum := by
  induction C with
  | nil => simp
  | cons i C ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    apply Nat.add_le_add _ ih
    simp only [Bundle.size,Lens.plan,sliced,List.length_map,Routes.size]
    suffices ∀ G : List Gate, (G.filter (payAt F i)).length ≤ (G.filter (privateAt F i)).length from this F
    intro G;induction G with
    | nil => simp
    | cons g G h =>
      rw [List.filter_cons,List.filter_cons]
      unfold payAt at h ⊢
      cases privateAt F i g <;> cases Lens.live F i g <;> simp only [Bool.false_and, Bool.true_and,if_true,Bool.false_eq_true,if_false,List.length_cons] <;> omega
end
end MC.Cut.Strip.Fold.Triad.Physical
