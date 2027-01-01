import Profiles
import SixRequired
import FourBound
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 3000000

theorem neededCount (t : Bool) (gs : List Gate) :
    (needed (core t) gs).length ≤ (gs.filter (outside t)).length := by
  have sub : ∀ x ∈ needed (core t) gs, x ∈ (gs.filter (outside t)).map val := by
    intro x m
    obtain ⟨a,h⟩ := List.mem_filter.mp (mem_distinct.mp m)
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at h
    have b : oddMask x = false := h.1.1
    have e : known t x = false := by simp only [known,b,h.2,Bool.or_self]
    rcases List.mem_append.mp a with l|i
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp l
      exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨u,
        beq_iff_eq.mpr ((kindN _ _).mpr e)⟩,rfl⟩
    have z := boundary_odd t x (List.mem_append.mpr (.inl i))
    simp [b] at z
  simpa only [List.length_map] using Sharing.length_le (distinct_nodup _) sub

theorem strongCost {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    (if t then 880 else 872 : Int) + 26 * (((gs.filter (hit t)).length : Int) - 32) ≤ invoice t gs := by
  have b := boundedBB t ok.1 fr
  have d := neededCount t gs
  rw [account]
  cases t
  · have e := MC.PairRank.spent ok.1 ok.2
    simp only [spend,Bool.false_eq_true,if_false] at *
    omega
  · have e := MC.Distance.spent ok.1 ok.2
    simp only [spend,if_true] at *
    omega

def shift (t : Bool) : Int := if t then 4 else 0
def Maximal (t : Bool) (gs : List Gate) (u : Int) : Prop :=
  Run t gs ∧ Least gs.length ∧ Bill gs (billKey t) u ∧
    ∀ b L v, Run b L → L.length = gs.length → Bill L (billKey b) v → v + shift b ≤ u + shift t

theorem peak {t : Bool} {gs : List Gate} (ok : Run t gs) :
    ∃ b L u, Maximal b L u ∧ L.length ≤ gs.length := by
  obtain ⟨a,C,h,l,e⟩ := minimal ok
  obtain ⟨_,u,_,_,key,_⟩ := transpose h (freshLeast h l)
  apply Classical.byContradiction
  intro fail
  have grow (n : Nat) : ∃ b L v, Run b L ∧ L.length = C.length ∧
      Bill L (billKey b) v ∧ (n : Int) ≤ v + shift b := by
    induction n with
    | zero =>
      exact ⟨a,C,u,h,rfl,key,by have := key.range; unfold shift; split <;> omega⟩
    | succ n ih =>
      obtain ⟨b,L,v,r,j,p,d⟩ := ih
      apply Classical.byContradiction
      intro no
      refine fail ⟨b,L,v,⟨r,j.symm ▸ l,p,?_⟩,by omega⟩
      intro c D w z q m
      have small : ¬ ((n.succ : Nat) : Int) ≤ w + shift c :=
        fun a => no ⟨c,D,w,z,q.trans j,m,a⟩
      omega
  obtain ⟨b,_,_,_,Z,bill,K⟩ := grow (12 * C.length + 5)
  have := bill.range
  unfold shift at K; split at K <;> omega

theorem nextPeak {t : Bool} {gs : List Gate} {u : Int} (h : Maximal t gs u) (n : gs.length ≤ 73) :
    ∃ L v, Maximal (!t) L v ∧ L.length = gs.length ∧ v = 12*X L + 10*Y L ∧
      (u = 12*X gs + 10*Y gs → 4*X L + X gs = (if t then 143 else 142 : Int)) := by
  obtain ⟨r,m,p,maxi⟩ := h
  obtain ⟨L,v,s,q,l,ineq,eq,_⟩ := iterate r m p
  have up := maxi _ _ _ s l q
  have low := strongCost r (freshLeast r m)
  have b := hits r
  have a : v + shift (!t) = u + shift t ∧
      invoice t gs + u = 12 * (gs.length : Int) + v := by
    cases t <;> simp [shift] at * <;> omega
  obtain ⟨normal,w⟩ := eq a.2
  refine ⟨L,v,⟨s,l.symm ▸ m,q,?_⟩,l,normal,?_⟩
  · intro k S x yes len bill
    rw [a.1]
    exact maxi k S x yes (len.trans l) bill
  intro prev
  have loadId := load_eq t gs
  cases t <;> simp [shift] at * <;> omega

/-- Four successive equalities have no solution in integer gate counts. -/
theorem noChain (t : Bool) (a b c d e : Int) (lo : 0 ≤ a) (hi : a ≤ 73)
    (e1 : 4*b + a = if t then 143 else 142)
    (e2 : 4*c + b = if !t then 143 else 142)
    (e3 : 4*d + c = if t then 143 else 142)
    (e4 : 4*e + d = if !t then 143 else 142) : False := by
  have gap : 448 < 16*e ∧ 16*e < 464 := by
    cases t <;> simp at * <;> omega
  omega

theorem bound74 {t : Bool} {gs : List Gate} (ok : Run t gs) : 74 ≤ gs.length := by
  apply Nat.le_of_not_gt
  intro small
  obtain ⟨_,_,_,p,l⟩ := peak ok
  obtain ⟨A,_,pa,la,ua,_⟩ := nextPeak p (by omega)
  obtain ⟨B,_,pb,lb,ub,ab⟩ := nextPeak pa (by omega)
  obtain ⟨C,_,pc,lc,uc,bc⟩ := nextPeak pb (by omega)
  obtain ⟨D,_,pd,ld,ud,cd⟩ := nextPeak pc (by omega)
  obtain ⟨E,_,_,_,_,de⟩ := nextPeak pd (by omega)
  have h := X_range A
  simp only [Bool.not_not] at ab bc cd de
  exact noChain _ (X A) (X B) (X C) (X D) (X E) h.1 (by omega)
    (ab ua) (by simpa only [Bool.not_not] using bc ub) (cd uc) (by simpa only [Bool.not_not] using de ud)

end MC.Reverse
namespace MC
theorem unrestricted74 {gs : List Gate} (hc : Computes gs) : 74 ≤ gs.length :=
  Reverse.bound74 (asRun hc)

theorem interval74 : (∀ gs, Computes gs → 74 ≤ gs.length) ∧ (∃ gs, Computes gs ∧ gs.length = 88) :=
  ⟨fun _ hc => unrestricted74 hc,upper88⟩

#print axioms MC.Reverse.strongCost
#print axioms MC.Reverse.noChain
#print axioms MC.Reverse.bound74
#print axioms MC.unrestricted74
#print axioms MC.interval74
end MC
