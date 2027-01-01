import PortalsBeyond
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

def Isolates (F : List Gate) (r : Nat) := ∃ f i g, Picks F r f i g

def bandCost (F : List Gate) (r : Nat) :=
  (arrivals F r).length + if Isolates F r then 1 else 0

theorem lossMem {b : Spot} {w : Ink} (u : b ∈ Lens.slots F) (v : block b.1 = r)
    (e : ¬Flow.active F w b.1 b.2) :
    b ∈ (Lens.slots F).filter (fun a => !(Flow.fee F (atBlock r) w a.1 a.2)) :=
  List.mem_filter.mpr ⟨u,by simp [Flow.fee,atBlock,v,e]⟩

theorem subsetLoss (p : Valid F) (l : Linear f) (A : Mask) (r : Nat) :
    arrivals F r ⊆ (Lens.slots F).filter
      (fun a => !(Flow.fee F (atBlock r) (revise F f A) a.1 a.2)) := by
  intro a u
  exact lossMem (List.mem_filter.mp u).1 (arrival.mp u).2.2.1 (importLost p l u A)

theorem Picks.extra (c : Picks F r f i g) : Earns F r ((arrivals F r).length + 1) := by
  obtain ⟨y,u,v,w,z⟩ := beyond c
  refine ⟨_,c.legal,?_⟩
  have nd : (y::arrivals F r).Nodup :=
    List.nodup_cons.mpr ⟨w,(slotsDistinct c.valid).filter _⟩
  apply subLen nd
  intro x h
  rcases List.mem_cons.mp h with rfl|h
  · exact lossMem u v z
  exact subsetLoss c.valid c.lin _ _ h

theorem baseline (p : Valid F) (r : Nat) :
    (arrivals F r).length ≤ loss F (atBlock r) seeAt := by
  apply subLen ((slotsDistinct p).filter _)
  intro a u
  obtain ⟨m,y,d,w⟩ := arrival.mp u
  obtain ⟨t,h⟩ := bitOf w
  exact lossMem (List.mem_filter.mp u).1 d (by
    rw [activeView];simp [lostEntry p ((portBit p m y).mp h)])

theorem charge (p : Valid F) (r : Nat) : Earns F r (bandCost F r) := by
  rw [bandCost];split
  next v => obtain ⟨_,_,_,w⟩ := v;exact w.extra
  exact ⟨_,ordinary p _,baseline p r⟩

/-- Keep the best proved saving for each block separately. -/
def due (F : List Gate) (r : Nat) :=
  max (max (Trail.guaranteed F r) (loss F (atBlock r) seeAt)) (bandCost F r)

theorem stronger (p : Valid F) (r : Nat) : CanSave F r (due F r) := by
  have left := floorIn p r
  have right := oldCredit p (charge p r)
  have mid : CanSave F r (loss F (atBlock r) seeAt) :=
    oldCredit p ⟨_,ordinary p _,Nat.le_refl _⟩
  have join {n m : Nat} (u : CanSave F r n) (v : CanSave F r m) : CanSave F r (max n m) := by
    by_cases z : n ≤ m
    · rwa [Nat.max_eq_right z]
    rwa [Nat.max_eq_left (by omega)]
  exact join (join left mid) right

theorem globalPrice (p : Valid F) :
    88 + (blocks.map (due F)).sum ≤ routedCost F :=
  Trail.aggregate p _ (stronger p)

theorem dueHere (p : Valid F) (m : r ∈ blocks) :
    88 + due F r ≤ routedCost F := by
  have h (L : List Nat) (a : r ∈ L) : due F r ≤ (L.map (due F)).sum := by
    induction L with
    | nil => contradiction
    | cons j L ih =>
      rw [List.map_cons,List.sum_cons]
      rcases List.mem_cons.mp a with rfl|a
      · omega
      have := ih a;omega
  exact Nat.le_trans (Nat.add_le_add_left (h blocks m) _) (globalPrice p)

theorem bounded (p : Valid F) (m : r ∈ blocks) (n : routedCost F ≤ 91) :
    (arrivals F r).length ≤ 3 ∧ ((arrivals F r).length = 3 → ¬Isolates F r) := by
  have h := dueHere p m
  unfold due bandCost at h
  constructor
  · split at h <;> omega
  intro e y
  rw [if_pos y] at h;omega

end
end MC.Cut.Strip.Portals
