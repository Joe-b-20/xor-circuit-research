import PortalClose
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Among three imports at least two are pure. Both pure imports span
the whole branch even when the third contribution is mixed. -/
theorem threeOrdinary (p : Valid F) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s)
    (ord : NoSeven F s) (e : arrivals F s = [a,d,o]) : 77 ≤ F.length := by
  obtain ⟨iso,unique⟩ := (localFour p m cap nl).2.2.1 (by simp [e])
  have nd : (arrivals F s).Nodup := (slotsDistinct p).filter _
  simp [e] at nd
  have ma : a ∈ arrivals F s := by simp [e]
  have md : d ∈ arrivals F s := by simp [e]
  have mo : o ∈ arrivals F s := by simp [e]
  have law := tripleLaw p iso e
  have nz : signal F a ≠ 0 := (arrival.mp ma).2.2.2
  by_cases ha : signal F a ∈ stage F
  · by_cases hd : signal F d ∈ stage F
    · refine planeOrdinary p bx tn cov m cap nl ord ma md ha hd ?_
      intro k v;simp [e] at v;rcases v with rfl|rfl|rfl <;> unfold Portals.plane <;> bv_decide
    have ho : signal F o ∈ stage F := Classical.byContradiction fun n => nd.2 (unique _ md hd _ mo n)
    refine planeOrdinary p bx tn cov m cap nl ord ma mo ha ho ?_
    intro k v;simp [e] at v;rcases v with rfl|rfl|rfl <;> unfold Portals.plane <;> bv_decide
  have hd : signal F d ∈ stage F := Classical.byContradiction fun n => nd.1.1 (unique _ ma ha _ md n)
  have ho : signal F o ∈ stage F := Classical.byContradiction fun n => nd.1.2 (unique _ ma ha _ mo n)
  refine planeOrdinary p bx tn cov m cap nl ord md mo hd ho ?_
  intro k v;simp [e] at v;rcases v with rfl|rfl|rfl <;> unfold Portals.plane <;> bv_decide

/-- The residual branch has one mixed (therefore basic) import and
one pure import using a nonstage operand. -/
def MixedTwo (F : List Gate) (s : Nat) :=
  ∃ a d, (arrivals F s = [a,d] ∨ arrivals F s = [d,a]) ∧
    signal F a ∉ stage F ∧ Basic F a ∧ signal F a = val a.2 ∧
    seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1 ∧
    signal F d ∈ stage F ∧ ¬Basic F d ∧ signal F a ≠ signal F d

theorem unpaired (p : Valid F) (cap : ∀ n, CanSave F s n → n ≤ 4)
    (e : arrivals F s = [a,d] ∨ arrivals F s = [d,a])
    (ha : signal F a ∉ stage F) : MixedTwo F s := by
  have k (v) : v ∈ arrivals F s ↔ v = a ∨ v = d := by
    rcases e with h|h <;> simp [h,or_comm]
  have ma := (k a).mpr (.inl rfl)
  have md := (k d).mpr (.inr rfl)
  have nd : (arrivals F s).Nodup := (slotsDistinct p).filter _
  have n : a ≠ d := by rcases e with t|t <;> simpa [t,ne_comm] using nd
  have ne : signal F a ≠ signal F d := fun x => ha (equalStage p ma md n x)
  obtain ⟨eq,y,z,w,h⟩ := importedValue p ma ha
  have ba : Basic F a := ⟨y,z⟩
  have nb : ¬Basic F d := by
    intro bd
    obtain ⟨_,u⟩ := Ripple.initial p k ne
    obtain ⟨_,v⟩ := Ripple.initial p (a:=d) (b':=a) (r:=s) (fun i => (k _).trans or_comm) ne.symm
    have both (t) (m : t ∈ arrivals F s) : Basic F t := by
      rcases (k _).mp m with rfl|rfl <;> assumption
    have l := cap _ (oldCredit p (Ripple.plusThree u v n both))
    rcases e with h|h <;> simp [h] at l
  have st : signal F d ∈ stage F := by
    apply Classical.byContradiction;intro t
    obtain ⟨_,g,h,_⟩ := importedValue p md t
    exact nb ⟨g,h⟩
  exact ⟨a,d,e,ha,ba,eq,w,h,st,nb,ne⟩

/-- No assumptions on circuit size other than the stated cap of 76.
A branch of local saving at most four, opposite an ordinary straight
block, must import a pure stripe-seven value or have the mixed pair shape. -/
theorem narrow (p : Valid F) (small : F.length ≤ 76) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s) :
    (∃ a ∈ arrivals F s, signal F a ∈ stage F ∧ localTo 7 (signal F a)) ∨ MixedTwo F s := by
  by_cases seven : ∃ a ∈ arrivals F s, signal F a ∈ stage F ∧ localTo 7 (signal F a)
  · exact .inl seven
  right
  have ord : NoSeven F s := fun a m h l => seven ⟨a,m,h,l⟩
  obtain ⟨l,h,_,st⟩ := localFour p m cap nl
  have mixed : ∃ a ∈ arrivals F s, signal F a ∉ stage F := by
    apply Classical.byContradiction;intro q
    have := pureOrdinary p bx tn cov m cap nl ord
      (fun a m => Classical.byContradiction fun k => q ⟨a,m,k⟩)
    omega
  obtain ⟨z,u,n⟩ := mixed
  have lt : (arrivals F s).length < 4 := Nat.lt_of_not_le fun y => n (st y _ u)
  match e : arrivals F s with
  | [] | [_] => simp [e] at l
  | _::_::_::_::_ => simp [e] at lt;omega
  | [a,d,o] => have := threeOrdinary p bx tn cov m cap nl ord e;omega
  | [a,d] =>
    simp [e] at u
    rcases u with rfl|rfl
    · exact unpaired p cap (.inl e) n
    exact unpaired p cap (.inr e) n
end
end MC.Cut.Strip.Fold.Triad.PortalFour
