import PortalCube
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- A branch at the saving-four boundary can have at most four entries.
With three entries at most one is mixed. With four all are stage imports. -/
theorem localFour (p : Valid F) (m : s ∈ affected F)
    (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s) :
    2 ≤ (arrivals F s).length ∧ (arrivals F s).length ≤ 4 ∧
    (3 ≤ (arrivals F s).length → ¬Isolates F s ∧
       ∀ a ∈ arrivals F s, signal F a ∉ stage F →
        ∀ d ∈ arrivals F s, signal F d ∉ stage F → a = d) ∧
    (4 ≤ (arrivals F s).length → ∀ a ∈ arrivals F s, signal F a ∈ stage F) := by
  have a := cap _ (Portals.stronger p s)
  refine ⟨?_,by unfold Portals.due bandCost at a;split at a <;> omega,?_,
    fun l _ u => fullStage p (by omega : Portals.due F s ≤ (arrivals F s).length) u⟩
  · obtain ⟨v,h⟩ := Bridge.entryAt p m
    match g : arrivals F s with
    | [] => simp [g] at h
    | [z] =>
      have mz : z ∈ arrivals F s := by simp [g]
      exfalso;apply nl
      by_cases st : signal F z ∈ stage F
      · have ne : signal F z ≠ 0 := (arrival.mp mz).2.2.2
        obtain ⟨w,h,u⟩ := laneStage p st ne
        exact .inr (.inl ⟨w,_,h,u,st,ne,by simp [g]⟩)
      exact .inl ⟨z,g,Beyond.oneForked p g,importedValue p mz st⟩
    | _::_::_ => simp
  intro n
  have t : Ripple.TightAt F s seeAt := by
    unfold Ripple.TightAt;unfold Portals.due at a;omega
  refine ⟨?_,fun _ m h _ v n => (Ripple.ordinaryStrict p s).rootUnique t
    (Ripple.mixedRoot p m h) (Ripple.mixedRoot p v n)⟩
  intro h
  have := cap _ (oldCredit p (Ripple.twoExtra h));omega

def PlaneEntry (F : List Gate) (s : Nat) :=
  ∃ a ∈ arrivals F s, ∃ d ∈ arrivals F s, signal F a ≠ signal F d ∧
    ∀ z ∈ arrivals F s, Portals.plane (signal F a) (signal F d) (signal F z)

def CubeEntry (F : List Gate) (s : Nat) :=
  ∃ a d o e, arrivals F s = [a,d,o,e] ∧ signal F a ≠ signal F d ∧
    signal F a ≠ signal F o ∧ signal F d ≠ signal F o ∧
    signal F a ^^^ signal F d ^^^ signal F o = signal F e

theorem pureClass (p : Valid F) (m : s ∈ affected F)
    (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F) :
    PlaneEntry F s ∨ CubeEntry F s := by
  obtain ⟨n,h,iso,_⟩ := localFour p m cap nl
  obtain ⟨i,mi⟩ := Bridge.entryAt p m
  have nz (z) (m : z ∈ arrivals F s) : signal F z ≠ 0 := (arrival.mp m).2.2.2
  have diff : ∃ j ∈ arrivals F s, signal F i ≠ signal F j := by
    apply Classical.byContradiction;intro bad
    obtain ⟨t,b,l⟩ := laneStage p (st i mi) (nz _ mi)
    apply nl;exact .inr (.inl ⟨t,_,b,l,st _ mi,nz _ mi,
      fun j mj => Eq.symm (Classical.byContradiction fun k => bad ⟨j,mj,k⟩)⟩)
  obtain ⟨j,mj,ne⟩ := diff
  suffices (∀ z ∈ arrivals F s, Portals.plane (signal F i) (signal F j) (signal F z)) ∨ CubeEntry F s by
    exact this.imp_left (fun k => ⟨i,mi,j,mj,ne,k⟩)
  match e : arrivals F s with
  | [] | [_] => simp [e] at n
  | _::_::_::_::_::_ => simp [e] at h
  | [a,d] =>
    left;intro z mz
    have E (k) (m : k ∈ arrivals F s) : signal F k = signal F a ∨ signal F k = signal F d := by
      simp [e] at m;rcases m with rfl|rfl <;> simp
    have := E i mi; have := E j mj; have := E z (e.symm ▸ mz);unfold Portals.plane;bv_decide
  | [a,d,o] =>
    left;intro z mz
    have E (k) (m : k ∈ arrivals F s) : signal F k = signal F a ∨ signal F k = signal F d ∨
        signal F k = signal F o := by
      simp [e] at m;rcases m with rfl|rfl|rfl <;> simp
    have := E i mi; have := E j mj; have := E z (e.symm ▸ mz)
    have := tripleLaw p (iso (by simp [e])).1 e;unfold Portals.plane;bv_decide
  | [a,d,o,q] =>
    have E (k) (m : k ∈ arrivals F s) :
        oneOf (signal F a) (signal F d) (signal F o) (signal F q) (signal F k) := by
      simp [e] at m;rcases m with rfl|rfl|rfl|rfl <;> simp [oneOf]
    rcases fourLaw p (iso (by simp [e])).1 e with z|z
    · by_cases b : signal F a ≠ signal F d ∧ signal F a ≠ signal F o ∧ signal F d ≠ signal F o
      · exact .inr ⟨a,d,o,q,e,b.1,b.2.1,b.2.2,by bv_decide⟩
      left;intro k mk
      have i1 := E i mi;have j1 := E j mj;have k1 := E k (e.symm ▸ mk)
      unfold oneOf at i1 j1 k1;unfold Portals.plane;bv_decide
    have ⟨_,a1,d1,o1,q1⟩ := inTriangle (nz _ (by simp [e])) (nz _ (by simp [e]))
      (nz _ (by simp [e])) (nz _ (by simp [e])) z (E i mi) (E j mj) ne
    left;intro k mk
    simp at mk;rcases mk with rfl|rfl|rfl|rfl <;> assumption
end
end MC.Cut.Strip.Fold.Triad.PortalFour
