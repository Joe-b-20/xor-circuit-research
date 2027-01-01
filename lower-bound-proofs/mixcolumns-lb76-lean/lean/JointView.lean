import FamilyExchange
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {I : Word}
def shift (M : Mask) (g : Gate) : Gate := (g.1 &&& M, g.2 &&& M)
def live (F : List Gate) (M : Mask) (g : Gate) :=
  liveImage (0 :: stage F) (fun x => x &&& M) g

def onSide (F : List Gate) (B : Nat → Bool) (g : Gate) :=
  decide (val g ∉ stage F ∧ reaches F B (val g))

def active (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  onSide F B g && live F M g

def mustPay (M : Mask) (g : Gate) :=
  decide (g.1 &&& M ≠ 0 ∧ g.2 &&& M ≠ 0 ∧ (g.1 &&& M ≠ g.1 ∨ g.2 &&& M ≠ g.2))

def rebuild (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ((F.filter (active F B M)).filter (fun g => !across F whole B g || mustPay M g)).map (shift M)

def mapped (F : List Gate) (M : Mask) (i : Nat) :=
  ((cone F i).filter (live F M)).map (shift M)

theorem sideRun (p : Valid F) (B : Nat → Bool) :
    containsAll (0 :: stage F) (F.filter (onSide F B)) := by
  refine (subRun (F:=F) (0::stage F) (fun x => x ∉ stage F ∧ reaches F B x)
    (fun _ m => List.mem_cons_of_mem _ ((stageInfo p.fr).1 m)) ?_
    (List.Subset.refl F) p.ok.1).1
  intro g m v
  have pick (x) (hx : reaches F B x) :
      (x ∉ stage F ∧ reaches F B x) ∨ x ∈ 0 :: stage F := by
    by_cases y : x ∈ stage F
    · exact .inr (List.mem_cons_of_mem _ y)
    exact .inl ⟨y,hx⟩
  exact ⟨pick _ (follow m v.2).1,pick _ (follow m v.2).2⟩

theorem reuseList (f : Gate → Gate) (C : Gate → Bool)
    (r : containsAll I (L.map f)) (w : ∀ g ∈ L, ¬C g → val (f g) ∈ I) :
    containsAll I ((L.filter C).map f) ∧ (L.map f).map val ++ I ⊆
      ((L.filter C).map f).map val ++ I := by
  induction L with
  | nil => exact ⟨True.intro,List.Subset.refl _⟩
  | cons g G ih =>
    obtain ⟨a,b,d⟩ := r
    obtain ⟨t,u⟩ := ih d (fun j m => w j (List.mem_cons_of_mem _ m))
    rw [List.filter_cons];split
    next h =>
      refine ⟨⟨u a,u b,t⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|q
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (u q)
    next h =>
      refine ⟨t,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|q
      · exact List.mem_append.mpr (.inr (w _ List.mem_cons_self h))
      exact u q

theorem already (m : g ∈ F) (l : live F M g)
    (n : ¬(!across F whole B g || mustPay M g)) :
    shift M g = g ∧ g ∈ outside F B := by
  obtain ⟨u,v,_⟩ := of_decide_eq_true l
  have y : across F whole B g := by
    apply Classical.byContradiction;intro h;exact n (by simp [h])
  have a : ¬ (g.1 &&& M ≠ g.1 ∨ g.2 &&& M ≠ g.2) :=
    fun h => n (Bool.or_eq_true_iff.mpr (.inr (decide_eq_true ⟨u,v,h⟩)))
  simp only [not_or,not_not] at a
  exact ⟨by simp [shift,a],List.mem_filter.mpr ⟨m,decide_eq_true (.inr (acrossIff.mp y).2.2)⟩⟩

theorem rebuildOK (p : Valid F) (w : Window B M) :
    containsAll (free F B) (rebuild F B M) := by
  have z : ∀ x ∈ 0 :: stage F, x &&& M ∈ 0 :: stage F := by
    intro x m
    rcases stageProject p w m with e|e <;> rw [e]
    · exact List.mem_cons_self
    exact m
  have d := (viewRun (sideRun p B) (fun x => x &&& M) (by intro x y;bv_decide) z).1
  change containsAll (0::stage F) ((((F.filter (onSide F B)).filter (live F M))).map (shift M)) at d
  rw [List.filter_filter] at d
  have eq : (fun g => live F M g && onSide F B g) = active F B M := by
    funext g; simp [active,Bool.and_comm]
  rw [eq] at d
  have k : containsAll (free F B) ((F.filter (active F B M)).map (shift M)) :=
    Bundle.monoRun d (outsideOK p B).2.1
  refine (reuseList _ (fun g => !across F whole B g || mustPay M g) k ?_).1
  intro g m n
  obtain ⟨u,t⟩ := List.mem_filter.mp m
  obtain ⟨e,o⟩ := already u (Bool.and_eq_true_iff.mp t).2 n
  rw [e];exact List.mem_append.mpr (.inl (List.mem_map_of_mem o))

theorem mappedIn (p : Valid F) (w : Window B M) :
    Offers F B (mapped F M) ∧
    ∀ i ∈ blocks, B i → mapped F M i ⊆ rebuild F B M ++ outside F B := by
  constructor
  · intro i s b
    apply maskOffer p s M w.stripes
    intro j t e x m
    exact w.outputs x ⟨j,t,by rw [e];exact b,m⟩
  intro i s b g m
  obtain ⟨h,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,l⟩ := List.mem_filter.mp u
  obtain ⟨k,d⟩ := List.mem_filter.mp v
  obtain ⟨n,j,a,y,z⟩ := of_decide_eq_true d
  have r : onSide F B h := decide_eq_true ⟨n,j,a,by rw [beq_iff_eq.mp y];exact b,z⟩
  by_cases t : (!across F whole B h || mustPay M h) = true
  · exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr ⟨r,l⟩⟩,t⟩)))
  have q := already k l t
  exact List.mem_append.mpr (.inr (q.1.symm ▸ q.2))
#print axioms rebuildOK
end
end MC.Cut.Strip.Fold.Triad.Core
