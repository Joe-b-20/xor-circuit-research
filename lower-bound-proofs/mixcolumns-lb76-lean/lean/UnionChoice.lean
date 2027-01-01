import UnionAccount
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2500000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {w : Choice3}

def signature (t : Bool) (L : List Choice3) (z : Mask) := L.map fun v => check t v z

theorem addCheck (t : Bool) (v : Choice3) : Additive (check t v) := by
  intro x y
  unfold check test2
  rw [signalAdd t _ x y,signalAdd t _ x y];bv_decide

def series (t : Bool) (L : List Choice3) : Code (List Bool) where
  key := signature t L
  blank := L.map fun _ => false
  cancel := by
    intro x y
    unfold signature
    induction L with
    | nil => simp
    | cons w L ih =>
      simp only [List.map_cons,List.cons.injEq,ih,addCheck t w x y]
      cases check t w x <;> cases check t w y <;> simp

theorem series_lit (t : Bool) (L : List Choice3) : (series t L).lit = cover t L := by
  funext x
  simp only [Code.lit,series,signature]
  induction L with
  | nil => simp [cover]
  | cons w L ih =>
    rw [cover,join,← ih]
    apply Bool.eq_iff_iff.mpr
    simp [ne_eq];cases check t w x <;> simp

theorem account (p : Duality t F T U) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ w ∈ L, Valid t F w) :
    let C := series t L
    let r := 4*L.length
    let m := mass (!t) T C.lit
    let b := mass (!t) T (fun z => !C.lit z)
    let c := Demand.overlaps t (L.map Prod.fst)
    r ≤ m+c ∧ m ≤ r ∧ F.length = m+b ∧ r+b ≤ F.length+c ∧
      m + C.ins = C.outs (!t) + 2*C.erased T + C.mixed T ∧
      ∀ W, C.New (!t) W → C.outs (!t) + 2*C.erased T + W.length ≤ r+C.ins := by
  dsimp only
  have a := unionBounds p L nd ok
  dsimp only at a
  rw [← series_lit] at a
  have e := allMass p (series t L).lit
  refine ⟨a.1,a.2,e,by omega,(series t L).ledger p,?_⟩
  intro W v
  exact Nat.le_trans ((series t L).price p v) (Nat.add_le_add_right a.2 _)
#print axioms MC.Footprint.account
end MC.Footprint
