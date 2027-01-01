import TrailRequired
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}

theorem sharedMem : h ∈ Routes.shared F ↔ h ∈ F ∧ 1 < weightAt F h := by
  simp only [Routes.shared,List.mem_filter,decide_eq_true_eq,extraAt]
  exact and_congr_right (fun _ => by omega)

theorem ownerUnique (m : h ∈ Routes.shared F) (n : g ∈ Routes.shared F)
    (y : Observer F T h k) (z : Observer F T g k) : h = g := by
  obtain ⟨a,b⟩ := sharedMem.mp m
  obtain ⟨c,d⟩ := sharedMem.mp n
  rcases y with ⟨rfl,_⟩|⟨_,l,u,_,f⟩ <;> rcases z with ⟨rfl,_⟩|⟨_,s,w,_,o⟩
  · rfl
  · omega
  · omega
  exact o _ a b u

theorem awayOwner
    (y : Observer F T h k) (u : j ∈ usesAt F k)
    (t : Nat) (n : T.getLsbD t) (e : awayAt j t) : k = h := by
  rcases y with ⟨rfl,_⟩|⟨_,s,_,⟨i,v,a⟩,_⟩
  · rfl
  have b := visible a n
  have z := Lens.uniq (by unfold weightAt at s;omega : (usesAt F k).length ≤ 1) u v
  exact (b (z ▸ e)).elim

theorem separateUse (q : Exact F T r) (w : T.getLsbD t)
    (m : h ∈ Routes.shared F) (o : Observer F T h k)
    (s : Sends F t (i,h) a) : k ≠ a.2 := by
  intro eq;subst k
  have y := awayOwner o s.2.1 _ w s.2.2.1
  have u : Child h a.2 := s.2.2.2.1
  rw [y] at u
  exact irreflexive q.valid (sharedMem.mp m).1 u

def Owners (F : List Gate) (T : Mask) (d : Spot) :=
  ∃ f : Gate → Gate, ((Routes.shared F).map f).Nodup ∧
    ((Routes.shared F).map f).length = repeats F ∧
    ∀ h ∈ Routes.shared F, Observer F T h (f h) ∧ f h ∈ F ∧ f h ≠ d.2 ∧
      ∀ t, T.getLsbD t → ∀ i a, Sends F t (i,h) a → f h ≠ a.2

theorem owners (q : Exact F T r) (z : ExitAt F r T d) : Owners F T d := by
  have a (h : Gate) : ∃ k, h ∈ Routes.shared F → Observer F T h k := by
    by_cases m : h ∈ Routes.shared F
    · obtain ⟨g,b⟩ := observer q (sharedMem.mp m).1 (sharedMem.mp m).2
      exact ⟨g,fun _ => b⟩
    exact ⟨h,fun t => (m t).elim⟩
  let f := fun h => Classical.choose (a h)
  have b (h) (m : h ∈ Routes.shared F) : Observer F T h (f h) := Classical.choose_spec (a h) m
  have nd : (Routes.shared F).Nodup := (gatesND q.valid.fr).filter _
  refine ⟨f,injMapND nd ?_,by rw [List.length_map,q.number],?_⟩
  · intro x m y n e
    exact ownerUnique m n (b x m) (by rw [e];exact b y n)
  intro h m
  have l := b h m
  refine ⟨l,?_,?_,fun t w _ _ => separateUse q w m l⟩
  · rcases l with ⟨e,_⟩|e
    · rw [e];exact (sharedMem.mp m).1
    exact e.1
  intro e
  obtain ⟨t,w⟩ := bitOf q.nz
  have v := z.2.2.2.2.2.2.1 t w
  have y : d ∈ collide F r t := by rw [v];simp
  have j := (localMem.mp (List.mem_filter.mp y).1).2.2.2
  rw [e] at l
  have h1 := awayOwner l z.2.1 t w j
  have k := (sharedMem.mp m).2
  rw [←h1,exitOrdinary q z] at k;omega
#print axioms owners

end
end MC.Cut.Strip.Trail
