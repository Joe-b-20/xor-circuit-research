import EchoLinear
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {U d : Flag}
def wt (L : Word) (f : Flag) := (L.filter f).length

/-- Count paid internal corrections, allowing an arbitrary set of them. -/
def charge (I : Word) (b d : Flag) (G : List Gate) :=
  (G.filter (fun g => !I.contains (val g) && !b (val g) && d (val g))).length

theorem Linked.extras (p : Linked I b G U d f) :
    (G.filter (extra I b f)).length = charge I b d G := by
  unfold charge
  congr 1
  apply List.filter_congr
  intro g m
  by_cases z : val g ∈ I
  · simp [extra,z]
  cases a : b (val g)
  · rw [extra,p.change m z a,a]
  simp [extra,a]

theorem noCharge (I : Word) (b : Flag) (G : List Gate) :
    charge I b silent G = 0 := by
  simp [charge,silent]

structure Code (P : Bundle.Plan) (j : Nat) (T : Mask) (L : Word) : Prop where
  ok : Bundle.Valid P
  size : Bundle.totalCost P ≤ 88
  pos : j ∈ positions
  view : seeAt j T = T
  choices : Choices (Bundle.supply P j) T L.contains
  sub : L ⊆ (jobs P j).map val
  nd : L.Nodup

variable {L : Word}

theorem Code.distance (c : Code P j T L)
    (p : Linked (Bundle.supply P j) L.contains (jobs P j) U d f) :
    wt L U ≤ charge (Bundle.supply P j) L.contains d (jobs P j) + wt (goals j) f := by
  have a : Setup P j T L.contains f := ⟨c.ok,c.pos,c.view,c.choices,p.init⟩
  have v := price a
  have y : (L.filter U).length ≤ (((jobs P j).filter (saved L.contains f)).map val).length := by
    apply subLen (c.nd.filter _)
    intro x m
    obtain ⟨b,z⟩ := List.mem_filter.mp m
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp (c.sub b)
    have h := List.contains_iff_mem.mpr b
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨w,by
      rw [saved,p.step g w (c.choices.2 _ h).1,if_pos h,h,z];rfl⟩,rfl⟩
  rw [List.length_map] at y
  rw [p.extras] at v
  have := c.size
  unfold wt;omega

theorem Code.expand (c : Code P j T L)
    (p : Linked (Bundle.supply P j) L.contains (jobs P j) U silent f) :
    wt L U ≤ wt (goals j) f := by
  simpa only [noCharge,Nat.zero_add] using c.distance p

structure System (F H : List Gate) (j : Nat) (T : Mask) : Prop where
  code : Code (model F H) j T (band F j)
  orig : jobs (model F H) j ⊆ F
  valid : Valid F

theorem system (q : Exact F T r) (w : Prepared F T H) (s : j ∈ positions) (v : seeAt j T = T) :
    System F H j T := by
  obtain ⟨a,b⟩ := allSwitches q w v
  have ok := Flow.baseOK q.valid w.pool.wf w.pool.fr (promoted q.valid w.pool)
  exact ⟨⟨ok,modelCost q w.pool,s,v,a,b,bandND q.valid j⟩,original q v _,q.valid⟩

def Link (F H : List Gate) (j : Nat) (U d f : Flag) :=
  Linked (Bundle.supply (model F H) j) (band F j).contains F U d f

theorem System.assign (c : System F H j T) (U d : Flag) : ∃ f, Link F H j U d f :=
  realise _ _ _ _ c.valid.ok.1 c.valid.fr

theorem System.bound (c : System F H j T) (p : Link F H j U silent f) :
    wt (band F j) U ≤ wt (goals j) f := c.code.expand (Linked.sub p c.orig)

theorem System.capacity (c : System F H j T) : (band F j).length ≤ (goals j).length := by
  obtain ⟨f,p⟩ := c.assign (fun _ => true) silent
  have h := c.bound p
  simp [wt] at h
  rw [List.filter_eq_self.mpr (by intros;rfl)] at h
  exact Nat.le_trans h (List.length_filter_le _ _)

end
end MC.Cut.Strip.Echo
