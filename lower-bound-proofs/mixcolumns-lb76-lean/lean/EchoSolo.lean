import EchoPulse
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def Solo (j : Nat) := j ≠ 0 ∧ j ≠ 3

theorem sizeGoals (s : j ∈ positions) :
    (Solo j ∧ (goals j).length = 4) ∨ (¬Solo j ∧ (goals j).length = 8) := by
  have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by
    have h := List.mem_range.mp s;change j < 8 at h;omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold Solo <;> native_decide

theorem soloJobs (s : j ∈ positions) (y : Solo j) (P : Bundle.Plan) : jobs P j = P.run j := by
  have aux (L : List Nat) (n : L.Nodup) :
      jobsIn P j L = if j ∈ L then P.run j else [] := by
    induction L with
    | nil => simp [jobsIn]
    | cons i L ih =>
      have r : region j i ↔ i = j := by
        unfold Solo at y
        refine ⟨?_,.inl⟩
        rintro (e|⟨d,t⟩)
        · exact e
        have : i = 1 ∨ i = 4 := by simpa [dropHigh] using d
        omega
      obtain ⟨a,b⟩ := List.nodup_cons.mp n
      rw [show jobsIn P j (i::L) = (if region j i then P.run i else []) ++ jobsIn P j L
        from List.flatMap_cons,ih b]
      by_cases m : i = j
      · subst i;simp [r,a]
      simp [r,m,Ne.symm m]
  exact (aux positions List.nodup_range).trans (if_pos s)

theorem chargeOne (q : Exact F T r)
    (s : j ∈ positions) (v : seeAt j T = T) (y : Solo j) (x : Mask) :
    paid F H j (unitAt x) ≤ 1 := by
  have u := rawRun q s v H
  let D := fun g : Gate => !(Bundle.supply (model F H) j).contains (val g) &&
    !(band F j).contains (val g) && unitAt x (val g)
  have n := List.Nodup.sublist ((List.filter_sublist (p:=D)).trans u) (gatesND q.valid.fr)
  have b := injMapND (f:=val) n (fun g m h a z =>
    sameGate q.valid.fr (u.subset (List.mem_filter.mp a).1) (u.subset (List.mem_filter.mp m).1) z)
  have a := subLen b (ys:=[x]) (by
    intro z k
    obtain ⟨g,l,rfl⟩ := List.mem_map.mp k
    exact List.mem_singleton.mpr (beq_iff_eq.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp l).2).2))
  rw [List.length_map] at a
  unfold paid charge
  rw [soloJobs s y];exact a

def Allowed (A B C D : Sig) :=
  count4 D ≤ 1 ∨ D = A ∨ D = B ∨ D = C
def Restriction (F H : List Gate) (j : Nat) (a b c : Flag) :=
  let A := sig (goals j) a
  let B := sig (goals j) b
  let C := sig (goals j) c
  lone A B C ∨ (star A B C ∧
    (∀ x k, Link F H j silent (unitAt x) k → Allowed A B C (sig (goals j) k)) ∧
    (∀ d k, paid F H j d = 0 → Link F H j silent d k →
       sig (goals j) k = 0 ∨ sig (goals j) k = A &&& B &&& C))

theorem starLaw {z : Mask} {a b c : Flag} (q : Exact F T r) (w : Prepared F T H)
    (s : j ∈ positions) (v : seeAt j T = T) (y' : Solo j)
    (p : Triple F H j x y z a b c) : Restriction F H j a b c := by
  have u := system q w s v
  have h := ((sizeGoals s).resolve_right (fun z => z.1 y')).2
  unfold Restriction;dsimp only
  by_cases o : lone (sig (goals j) a) (sig (goals j) b) (sig (goals j) c)
  · exact .inl o
  obtain ⟨l,m,n⟩ := shape (p.valid u h) o
  exact .inr ⟨l,fun x _ z => m _ (p.passTest u h z (chargeOne q s v y' x)),
    fun _ _ e t => n _ (p.passTest u h t (Nat.le_of_eq e))⟩

end
end MC.Cut.Strip.Echo
