import PortalPure
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- The eight nonzero restrictions of the target rows to an ordinary stripe.
The final four use one gate from the first four. -/
def stripePlan (u : Nat) : List Gate :=
  [(spread u 1,spread u 2),(spread u 2,spread u 4),(spread u 4,spread u 8),(spread u 8,spread u 1),
   (spread u 3,spread u 4),(spread u 6,spread u 8),(spread u 12,spread u 1),(spread u 9,spread u 2)]

def targetAt (x : Mask) : Bool := positions.any fun i => (primary (col i)).contains x

def onTarget (u : Nat) (x : Mask) := if targetAt x then erase u x else x

theorem stripeTable (u) (h : u ∈ positions) (n : u ≠ 7) :
    readyList (0::inputs) (stripePlan u) ∧ bill (onTarget u) ≤ 8 ∧
    ∀ i ∈ positions, ∀ x ∈ primary (col i),
      onTarget u x ^^^ x ∈ (stripePlan u).map val ++ (0:Mask)::inputs := by
  have t : ∀ u ∈ positions, u ≠ 7 → readyList (0::inputs) (stripePlan u) ∧ bill (onTarget u) ≤ 8 ∧
    positions.all (fun i => (primary (col i)).all fun x =>
      ((stripePlan u).map val ++ (0:Mask)::inputs).contains (onTarget u x ^^^ x)) := by native_decide
  obtain ⟨a,b,c⟩ := t u h n
  refine ⟨a,b,?_⟩
  intro i j x y
  simpa using List.all_eq_true.mp (List.all_eq_true.mp c i j) x y
/-- Restrict the repair bill to the targets. In particular it is unnecessary
to produce all 15 nonzero nibbles in the erased stripe. -/
theorem stripeBuy (p : Valid F) (su : u ∈ positions) (un : u ≠ 7) :
    ∃ Q, Lin (erase u) ∧ Build [] Q ∧ Images F Q (erase u) ∧ Repair Q (erase u) 8 ∧
         Bundle.totalCost Q ≤ kept F + 8 := by
  obtain ⟨P,b,i,c⟩ := start p
  obtain ⟨rd,price,ok⟩ := stripeTable u su un
  obtain ⟨Q,q,inc,sup,cost⟩ := runList b (inputTop b) rd
  have lin : Lin (erase u) := by
    constructor
    · intro x y;unfold erase;bv_decide
    intro i _ x;unfold seeAt erase;bv_decide
  refine ⟨Q,lin,q,?_,?_,by rw [show (stripePlan u).length = 8 from rfl] at cost;omega⟩
  · intro x h
    by_cases z : nib u x = 0
    · have k : x &&& stripe u = 0 := by
        simpa using MC.Cut.extract u su x 0 (z.trans (nib0 _).symm)
      rw [show erase u x = x by unfold erase;bv_decide]
      exact inc (i h)
    have k : x &&& stripe u = x := (stageInfo p.fr).2.2.1 _ h _ su z
    rw [show erase u x = 0 by unfold erase;bv_decide]
    exact List.mem_cons_self
  have d : Delta Q (onTarget u) := by
    intro x
    by_cases h : targetAt x
    · obtain ⟨i,j,m⟩ := List.any_eq_true.mp h
      exact sup (ok i j x (by simpa using m))
    rw [onTarget,if_neg h,show x ^^^ x = 0 by bv_decide]
    exact List.mem_cons_self
  intro R r l m
  let τ := fun x => if targetAt x then x else erase u x
  obtain ⟨S,z,_,out,k⟩ := restore r m (σ:=onTarget u) (fun x => l (d x)) (τ:=τ)
    (by intro x;unfold τ onTarget;split <;> bv_decide)
  refine ⟨S,⟨z.wf,z.fr,z.ready,?_⟩,by omega⟩
  intro i h x y
  have hit : targetAt x := List.any_eq_true.mpr ⟨i,h,by simpa using y⟩
  have v := out i h x y
  simpa [τ,hit] using v

/-- For a shared ordinary stripe, when no branch entry equals X, none
of the straight readers can coincide with a branch reader. -/
theorem sameStripe (p : Valid F) (bx : Fold.Band F r t X) (tn : t ≠ 7)
    (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (lane : Ripple.InStripe F s t) (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F)
    (len : 3 ≤ (arrivals F s).length)
    (diff : ∀ a ∈ arrivals F s, X ≠ signal F a) : Charge F 11 := by
  obtain ⟨Q,lin,b,img,d,pr⟩ := stripeBuy p bx.pos tn
  have kill (j) (a) (m : a ∈ arrivals F j) : erase t (signal F a) = 0 := by
    have l : localTo t (signal F a) := by
      rcases cov _ _ m with rfl|rfl
      · rw [bx.imports _ m];exact bx.lane
      exact lane _ m
    unfold localTo at l;unfold erase;bv_decide
  have zx : erase t X = 0 := by have := bx.lane;unfold localTo at this;unfold erase;bv_decide
  let L := (arrivals F s).map Prod.snd
  have nd : L.Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p bx.pos lane h n y)
  have sub : L ⊆ F.filter (freeMap F (erase t)) := by
    intro g m;obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    exact ReaderCount.member (readerAt p h (st _ h)) (kill _ _ h)
  have away (g) (m : NextReader F X g) : g ∉ L := by
    intro v;obtain ⟨d,h,rfl⟩ := List.mem_map.mp v
    have y := readerAt p h (st _ h)
    exact separate p bx.pos bx.lane (lane _ h) (diff _ h) bx.st (st _ h) (ReaderCount.member m zx)
      (m.2.2.1.imp Eq.symm Eq.symm) (y.2.2.1.imp Eq.symm Eq.symm)
  obtain ⟨g,h,ne,m,n⟩ := bandReaders p bx
  have nd' : (g::h::L).Nodup := by simp [ne,away _ m,away _ n,nd]
  have save := subLen nd' (List.cons_subset.mpr ⟨ReaderCount.member m zx,
    List.cons_subset.mpr ⟨ReaderCount.member n zx,sub⟩⟩)
  simp only [L,List.length_cons,List.length_map] at save
  exact closed p lin b img d kill (by omega)
end
end MC.Cut.Strip.Fold.Triad.PortalFour
