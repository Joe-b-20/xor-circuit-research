import RouteCount
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
variable {tag : Gate → Mask}

theorem exposed (p : Forward F (F.map tag)) (g : Gate) :
    foreign F g ⊆ dirty F tag := by
  intro i m
  obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := trace p m
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,decide_eq_true (List.length_pos_of_mem h)⟩

theorem cap (p : Forward F (F.map tag)) :
    exposure F ≤ (shared F).length * (dirty F tag).length := by
  suffices ∀ T : List Gate, (T.map fun g => (foreign F g).length).sum ≤
      T.length * (dirty F tag).length from this _
  intro T
  induction T with
  | nil => simp
  | cons g T ih =>
    have e := subLen (show (foreign F g).Nodup from (show positions.Nodup by decide).filter _)
      (ys:=dirty F tag) (fun _ m => exposed p g m)
    rw [List.map_cons,List.length_cons,List.sum_cons,Nat.succ_mul];omega

theorem noExtra (p : Valid F) (h : exposure F ≤ absent F) : 87 ≤ F.length := by
  have := upperExposure p;have := balance F;have := route87 p;omega

theorem clean87 (h : Computes F) (r : Fresh F) (t : Record F (originKey false) (F.map tag))
    (l : lostCount false F tag = 0) : 87 ≤ F.length := by
  have p : Forward F (F.map tag) := ⟨asRun h,r,t⟩
  have a := dirtyCount F tag
  have b := cap p
  rw [show (dirty F tag).length = 0 by omega,Nat.mul_zero] at b
  exact noExtra ⟨h,r⟩ (by omega)

/-- The hypothesis only constrains input-to-output paths, including paths
that cancel within an output group. -/
def Stays (F : List Gate) := ∀ i ∈ positions, ∀ y ∈ primary (col i), Confined F i y

theorem stays87 (h : Computes G) (t : Stays G) : 87 ≤ G.length := by
  obtain ⟨F,s,w,r,v⟩ := reduce h.1
  have p : Valid F := ⟨⟨w,fun x m => v (h.2 _ m)⟩,r⟩
  have empty (g : Gate) : foreign F g = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i m e
    obtain ⟨⟨y,b,k⟩,n⟩ := of_decide_eq_true e
    apply n
    intro x q a
    apply t _ m _ b _ q
    have u : Leads F x y := by
      clear b
      induction k with
      | here => exact a
      | via _ l d ih => exact .via ih l d
    clear a b k
    induction u with
    | here => exact .here
    | via _ l d ih => exact .via ih (s.subset l) d
  have z : exposure F = 0 := zeros (by
    intro n m
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
    rw [empty];rfl)
  exact Nat.le_trans (noExtra p (by omega)) s.length_le

theorem allPrograms (h : Computes G) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Profile F tag K ∧
      87 ≤ routedCost F ∧ F.length + repeats F = routedCost F + absent F ∧
      repeats F ≤ exposure F ∧ exposure F ≤ (shared F).length * (dirty F tag).length ∧
      87 + Zones.blanks F ≤ F.length + Zones.copies F ∧
      (G.length ≤ 76 → 11 + absent F ≤ repeats F ∧ 11 + Zones.blanks F ≤ Zones.copies F) ∧
      (G.length ≤ 86 → 0 < lostCount false F tag ∧ 0 < exposure F ∧
        0 < Zones.copies F ∧ ¬Stays G ∧ ¬Zones.ClosedAt G) ∧
      (G.length ≤ 87 → (absent F < repeats F ∨
        routedCost F = 87 ∧ F.length = 87 ∧ repeats F = absent F)) := by
  obtain ⟨F,f,K,s,v,a⟩ := allCircuits h
  have p : Forward F (F.map f) := ⟨asRun a.correct,a.fresh,a.record⟩
  have y : Valid F := ⟨a.correct,a.fresh⟩
  have r := route87 y
  have b := balance F
  have l := upperExposure y
  have q := (Zones.unrestrictedLedger a.correct).2.2.1
  have t := s.length_le
  refine ⟨F,f,K,s,v,a,r,b,l,cap p,q,by omega,?_,by omega⟩
  intro small
  have g : 0 < lostCount false F f := by
    apply Nat.lt_of_not_ge;intro u
    have := clean87 a.correct a.fresh a.record (by omega);omega
  exact ⟨g,by omega,by omega,fun u => (by have := stays87 h u;omega),
    fun u => (by have := Zones.closed87 h u;omega)⟩

#print axioms MC.Cut.Strip.Routes.allPrograms
#print axioms MC.Cut.Strip.Routes.clean87
#print axioms MC.Cut.Strip.Routes.stays87
end
end MC.Cut.Strip.Routes
