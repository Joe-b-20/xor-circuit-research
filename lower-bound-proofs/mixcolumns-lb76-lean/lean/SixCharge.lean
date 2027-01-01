import SixMissing
import LinkFrontier
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75 MC.PrivateHelper
set_option maxHeartbeats 2800000

theorem localCheck : ∀ q ∈ List.range 13, ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    let n : Int := r+u
    let b := adjusted r u
    let g := adjustedDark r u
    let i := plain r u
    let f := isFull r u
    let p := Five.price q u
    (q = 6 → 44*n ≤ 116+16*f+20*i+9*p+2*g+6*weight6 u) ∧
    6*n ≤ 18+pairCost u+i+b+g ∧
    (q ≠ 5 → 30*n ≤ 90+5*weightedU r u+5*p+2*b+8*g) := by native_decide

variable {t : Bool} {gs : List Gate}

theorem addUp (wf : wellFormed gs) (fr : Fresh gs) (low : (absent t gs).length ≤ 12)
    {H : Word} (s : H ⊆ helpers t gs) :
    let q := (absent t gs).length
    let n : Int := (allContacts t gs H).length
    let h : Int := H.length
    let b := total t gs H adjusted
    let g := total t gs H adjustedDark
    let i := total t gs H plain
    let f := total t gs H isFull
    let p := Five.bill t gs H
    (q = 6 → 44*n ≤ 116*h+16*f+20*i+9*p+2*g+6*(H.map (w6 t gs)).sum) ∧
    6*n ≤ 18*h+(usedPairs t gs H).length+i+b+g ∧
    (q ≠ 5 → 30*n ≤ 90*h+5*total t gs H weightedU+5*p+2*b+8*g) := by
  induction H with
  | nil =>
    simp only [Five.bill,total,allContacts,usedPairs,List.flatMap_nil,List.length_nil,
      List.map_nil,List.sum_nil];omega
  | cons x H ih =>
    obtain ⟨m,k⟩ := List.cons_subset.mp s
    specialize ih k
    have a : rCount t gs x ≤ 3 := (repLimit wf fr m).1
    have b : uCount t gs x ≤ (absent t gs).length := List.length_filter_le _ _
    have z := localCheck _ (List.mem_range.mpr (by omega : (absent t gs).length < 13))
      (rCount t gs x) (List.mem_range.mpr (by omega)) (uCount t gs x) (List.mem_range.mpr (by omega))
    simp only [Five.bill,total_cons,allContacts,usedPairs,List.flatMap_cons,
      List.length_append,List.length_map,orderSize,List.length_cons,List.map_cons,List.sum_cons,
      Int.natCast_add,Int.natCast_one,w6,pairCost,rCount,uCount] at ih z ⊢
    omega

def precise (t : Bool) (s x y : Int) (q a : Nat) :=
  let h := 43-x-y
  let k := y+s-q-needBits t
  let n := 32+h+q-(y+s-q)
  let f := min ((x+y-q)/3) (limitF t-2*a)
  let pairs := pairCost q-pairCost a
  let z : Int := 2*q+a
  let i := z+k
  let b : Int := 2*q
  let g := b+k
  let p := Five.limit q
  decide ((q = 6 → 44*n ≤ 116*h+16*f+20*i+9*p+2*g+24) ∧
    6*n ≤ 18*h+pairs+i+b+g ∧ (q ≠ 5 → 30*n ≤ 90*h+5*z+5*p+2*b+8*g))

def possibleS (t : Bool) (s x y : Int) (q : Nat) :=
  (options t s x y q).filter (precise t s x y q)

theorem sharpen (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 75)
    (r : overflowAt t gs ≤ 1) (low : (absent t gs).length ≤ 12) :
    (loaded t gs).length ∈ possibleS t (score t gs) (X gs) (Y gs) (absent t gs).length := by
  refine List.mem_filter.mpr ⟨charge ok fr n r low,?_⟩
  have a := budget ok.1 fr r
  have u := addUp ok.1 fr low (H:=helpers t gs) (List.Subset.refl _)
  have x := jointPrice ok fr
  have d := missingPairs ok.1 fr r
  have q := helpCount ok fr
  have k := labelCounts ok.1 fr t
  have g := minimumContacts ok fr
  have f := fullBudget ok.1 fr t
  have i := Five.packing ok.1 fr t
  have b := PrivateHelper.cost ok fr
  have p : (absent t gs).length = 6 → ((helpers t gs).map (w6 t gs)).sum ≤ 4 :=
    fun e => packingSix ok.1 fr e
  change ((loaded t gs).length : Int) ≤ limitS t ∧ stat t gs isFull +
    2*((loaded t gs).length : Int) ≤ limitF t at a
  dsimp only at u x
  unfold stat at *
  have fc : total t gs (helpers t gs) isFull ≤ min ((X gs + Y gs - (absent t gs).length)/3) (limitF t-2*(loaded t gs).length) := by omega
  have im : total t gs (helpers t gs) plain ≤ 2*((absent t gs).length : Int)+(loaded t gs).length+(Y gs+score t gs-(absent t gs).length-needBits t) := by omega
  have hm : ((helpers t gs).length : Int) = 43-X gs-Y gs := by omega
  have cm : 32+(43-X gs-Y gs)+(absent t gs).length-(Y gs+score t gs-(absent t gs).length) ≤ ((allContacts t gs (helpers t gs)).length : Int) := by omega
  have bm : total t gs (helpers t gs) adjustedDark ≤ 2*((absent t gs).length : Int)+(Y gs+score t gs-(absent t gs).length-needBits t) := by omega
  unfold precise
  apply decide_eq_true
  omega
#print axioms MC.Lane.sharpen
end MC.Lane
