import PortWide
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
open MC.Innovations (sums sumsize)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {P : Test}

private theorem generated {I : Word} (a : containsAll I F) :
    F.map val ++ I ⊆ sums I := by
  induction F with
  | nil => exact fun _ i => memberSum i
  | cons g G ih =>
    obtain ⟨l,r,w⟩ := a
    intro x m
    rcases List.mem_cons.mp m with rfl|i
    · exact Innovations.add (ih w l) (ih w r)
    exact ih w i

theorem capacity (p : Duality t F T U) (eq : U = F.map tag) (least : Least F.length)
    (grows : Growing P) :
    (U.filter P).length + (starts t P).length + 1 ≤
      2 ^ ((starts t P).length + lostCount t F tag) := by
  let G := F.filter (P ∘ tag)
  let A := starts t P
  let B := canceled t F tag
  have a : A.Sublist inputs := by
    rw [← (endpoints t).2.2.1]
    exact List.filter_sublist.map Prod.fst
  have l : (G.map val ++ A).Sublist (wires F) := (List.filter_sublist.map val).append a
  have d : ((0 : Mask)::(G.map val ++ A)).Nodup :=
    List.nodup_cons.mpr ⟨fun i => notZero p.ok p.fr least (l.subset i),(wiresND p.fr).sublist l⟩
  have s : (0 : Mask)::(G.map val ++ A) ⊆ sums (A ++ B) := by
    have k := generated (wideRun p eq grows)
    intro x i
    rcases List.mem_cons.mp i with rfl|m
    · exact Innovations.zero _
    apply k
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append.mpr (.inl m)
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl m)))
  have r := subLen d s
  rw [List.length_cons,List.length_append,List.length_map,sumsize,List.length_append] at r
  rw [eq,List.filter_map,List.length_map,← canceledLength];exact r

theorem thresholds :
    starts false (wide 3) = [unit 7, unit 15, unit 23, unit 31] ∧
    starts false (wide 5) = [unit 7, unit 15, unit 23, unit 31] ∧
    starts false (wide 6) = [] ∧
    (starts true (wide 3)).length = 12 ∧ starts true (wide 4) = [] := by native_decide

attribute [local irreducible] starts wide

theorem wideLimits (p : Duality false F T U) (eq : U = F.map tag) (least : Least F.length) :
    (U.filter (wide 3)).length + 5 ≤ 2 ^ (4 + lostCount false F tag) ∧
    (U.filter (wide 6)).length + 1 ≤ 2 ^ lostCount false F tag := by
  have a := capacity p eq least (widthGrows 3)
  have b := capacity p eq least (widthGrows 6)
  rw [thresholds.1] at a
  rw [thresholds.2.2.1,List.length_nil,Nat.zero_add,Nat.add_zero] at b
  exact ⟨a,b⟩

theorem noLoss (p : Duality false F T U) (eq : U = F.map tag) (least : Least F.length)
    (n : lostCount false F tag = 0) :
    (U.filter (wide 3)).length ≤ 11 ∧ (U.filter (wide 6)).length = 0 ∧
    containsAll [unit 7, unit 15, unit 23, unit 31] (F.filter (wide 3 ∘ tag)) := by
  have h := wideLimits p eq least
  have u := wideRun p eq (widthGrows 3)
  have v : canceled false F tag = [] :=
    List.eq_nil_of_length_eq_zero (by rw [canceledLength,n])
  rw [thresholds.1,v,List.append_nil] at u
  rw [n] at h
  exact ⟨by omega,by omega,u⟩

theorem backLimit (p : Duality true F T U) (eq : U = F.map tag) (least : Least F.length) :
    (U.filter (wide 4)).length + 1 ≤ 2 ^ lostCount true F tag := by
  have a := capacity p eq least (widthGrows 4)
  rw [thresholds.2.2.2.2,List.length_nil,Nat.zero_add,Nat.add_zero] at a
  exact a

/-- One common rank test over the entire forward circuit, with no
disjointness premise on the positions reached by the selected gates. -/
theorem hub (p : Duality false F T U) (eq : U = F.map tag) {D : Word}
    (v : D ⊆ (F.filter (wide 3 ∘ tag)).flatMap eqn) (n : IndependentAt 0x7f7f7f7f D) :
    D.length ≤ lostCount false F tag := by
  have b : (starts false (wide 3)).all (fun z => (z &&& 0x7f7f7f7f) == 0) := by native_decide
  exact wideRank p eq (widthGrows 3) (a:=0x7f7f7f7f) (fun z i => beq_iff_eq.mp (List.all_eq_true.mp b z i)) v n
#print axioms MC.Ports.noLoss
#print axioms MC.Ports.hub
end MC.Ports
