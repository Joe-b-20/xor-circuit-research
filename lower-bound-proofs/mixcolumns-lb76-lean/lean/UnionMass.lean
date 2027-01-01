import ArmFamily
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Demand
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {w v : Choice3}

def join (d e : Test) : Test := fun z => d z || e z

def cover (t : Bool) : List Choice3 → Test
  | [] => fun _ => false
  | w::L => join (check t w) (cover t L)

theorem sumUnion (p : Duality t F T U) (d e : Test) :
    mass (!t) T d + mass (!t) T e =
    mass (!t) T (join d e) + mass (!t) T (intersection d e) := by
  rw [p.bill,p.bill,p.bill,p.bill]
  clear p
  induction U with
  | nil => rfl
  | cons x U ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
    change _ = (if (d x || e x) then x::_ else _).length +
      (if (d x && e x) then x::_ else _).length
    cases i : d x <;> cases j : e x <;> simp <;> omega

theorem cost (p : Duality t F T U) (a : Valid t F w) (L : List Choice3)
    (n : w.1 ∉ L.map Prod.fst) (ok : ∀ v ∈ L, Valid t F v) :
    mass (!t) T (intersection (check t w) (cover t L)) ≤ Demand.possible t w.1 (L.map Prod.fst) := by
  induction L with
  | nil => rw [p.bill];simp [intersection,cover,Demand.possible]
  | cons v L ih =>
    rw [List.map_cons,List.mem_cons,not_or] at n
    have r := ih n.2 (fun u i => ok u (List.mem_cons_of_mem _ i))
    have s := oneOverlap p a (ok v List.mem_cons_self) n.1
    have o := sumUnion p (intersection (check t w) (check t v)) (intersection (check t w) (cover t L))
    have eq : join (intersection (check t w) (check t v)) (intersection (check t w) (cover t L)) =
        intersection (check t w) (cover t (v::L)) := by
      funext x;unfold intersection;rw [cover];unfold join;bv_decide
    rw [eq] at o
    unfold Demand.possible at r ⊢
    rw [List.map_cons,List.filter_cons]
    by_cases e : common t w.1 v.1 = true <;> simp [e] at s ⊢ <;> omega

theorem unionBounds (p : Duality t F T U) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ w ∈ L, Valid t F w) :
    let d := mass (!t) T (cover t L)
    4*L.length ≤ d + Demand.overlaps t (L.map Prod.fst) ∧ d ≤ 4*L.length := by
  induction L with
  | nil => simp [cover,p.bill]
  | cons w L ih =>
    obtain ⟨n,q⟩ := List.nodup_cons.mp nd
    have a := ok w List.mem_cons_self
    have b := fun u i => ok u (List.mem_cons_of_mem _ i)
    have r := ih q b
    have l := cost p a L n b
    have h := sumUnion p (check t w) (cover t L)
    have m : mass (!t) T (check t w) = 4 := Active.bill p a
    dsimp only at r ⊢
    rw [List.map_cons,Demand.overlaps,List.length_cons,cover]
    omega

theorem allMass (p : Duality t F T U) (D : Test) :
    F.length = mass (!t) T D + mass (!t) T (fun x => !D x) := by
  have r := partitionMass p (fun _ => true) D
  obtain ⟨tag,i,_⟩ := realize p.ok p.fr p.recd
  have u : mass (!t) T (fun _ => true) = F.length := by rw [p.bill,i,List.filter_eq_self.mpr (by simp),List.length_map]
  rw [u] at r
  simpa using r
#print axioms MC.Footprint.unionBounds
end MC.Footprint
