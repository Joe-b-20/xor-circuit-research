import BridgePath
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 7200000
variable {gs : List Gate} {h i : Mask}

theorem minimumSpread (wf : wellFormed gs) (fr : Fresh gs) (s : Source gs h i)
    (p : 1 ≤ (patch gs h).length) (q : 1 ≤ (patch gs i).length) :
    2*(close gs).length ≤ (holes true gs (close gs)).length+2 ∧
    (4 ≤ (Lane.loaded true gs).length → 2*(close gs).length ≤ (holes true gs (close gs)).length) := by
  refine ⟨by simpa using neighborhood fr s p q,?_⟩
  intro v
  obtain ⟨x,a⟩ := List.exists_mem_of_length_pos p
  obtain ⟨y,c⟩ := List.exists_mem_of_length_pos q
  obtain ⟨_,b,mb,e,_⟩ := patchInfo a
  obtain ⟨_,l,ml,f,_⟩ := patchInfo c
  have n := s.info.2.2.1
  have k : Near (x ^^^ y) 4 := by
    rw [show x ^^^ y = (b ^^^ l) ^^^ (h ^^^ i) by bv_decide]
    exact ((atom mb).add (atom ml)).add n
  apply pathCost wf fr v (patchClose _ _ a) (patchClose _ _ c) k
  rw [patchDebt n a c];exact s.info.2.2.2.1

def slack4 (gs : List Gate) : Int :=
  let H := helpers true gs
  10*(H.length:Int) + 2*stat true gs isFull + 2*stat true gs weightedU +
    (packOn true gs H (close gs)).length + 2*((packOn true gs H (far gs)).length:Int) -
    4*((allContacts true gs H).length:Int)
def slack6 (gs : List Gate) : Int :=
  let H := helpers true gs
  18*(H.length:Int) + 3*stat true gs weightedU + (packOn true gs H (close gs)).length +
    3*((packOn true gs H (far gs)).length:Int) - 6*((allContacts true gs H).length:Int) -
    2*stat true gs PrivateHelper.eligible

theorem shortRow (ok : Run true gs) (fr : Fresh gs) (hi : (absent true gs).length ≤ 9)
    (a : Weak gs) (pos : 1 ≤ (far gs).length) (d : (far gs).length ≤ 2) (m : h ∈ shadow gs)
    (s : (patch gs h).length + (far gs).length ≤ 2) :
    6-4*((patch gs h).length:Int) ≤ slack4 gs ∧ 6 ≤ slack6 gs := by
  have u := a h m
  have v := splitPatch gs h
  have w := subLen (longND fr h) (longSub gs h)
  obtain ⟨k,b⟩ := List.mem_filter.mp m
  have i := (separateRows ok.1 fr hi (by omega) (H:=helpers true gs)
    (List.Subset.refl _)).2.2.2.2.2 h k (of_decide_eq_true b) (by omega) (by omega)
  unfold slack4 slack6 stat;dsimp only;omega

def splitTest (l d a g : Nat) (s t : Int) :=
  (d = 1 → 2*l ≤ g+2 ∧ (4 ≤ a → 2*l ≤ g) ∧ ((4 ≤ l ∧ 4*l ≤ g+8) ∨ (2 ≤ s ∧ 6 ≤ t))) ∧
  (d = 2 → 2*l ≤ g+2 ∨ 6 ≤ s)

theorem splitRule (ok : Run true gs) (fr : Fresh gs) (hi : (absent true gs).length ≤ 9)
    (a : Weak gs) (b2 : b gs = 2) :
    splitTest (close gs).length (far gs).length (Lane.loaded true gs).length
      (holes true gs (close gs)).length (slack4 gs) (slack6 gs) := by
  obtain ⟨h,i,p⟩ := clash ok (by omega)
  have m := p.info.1
  have n := p.info.2.1
  have f (j) (l : j ∈ shadow gs) : 2 ≤ (patch gs j).length + (far gs).length := by
    have := a j l
    have := splitPatch gs j
    have := subLen (longND fr j) (longSub gs j)
    omega
  have k := f _ m
  have l := f _ n
  constructor
  · intro d
    obtain ⟨u,v⟩ := minimumSpread ok.1 fr p (by omega) (by omega)
    refine ⟨u,v,?_⟩
    by_cases x : 2 ≤ (patch gs h).length
    · by_cases y : 2 ≤ (patch gs i).length
      · have nd : (patch gs h ++ patch gs i).Nodup := List.nodup_append.mpr
          ⟨patchND fr h,patchND fr i,fun _ j _ k e => p.info.2.2.2.2.2 _ j _ k (.inl e)⟩
        have t := subLen (ys:=close gs) nd (fun _ r => (List.mem_append.mp r).elim
          (fun j => patchClose gs h j) (fun j => patchClose gs i j))
        rw [List.length_append] at t
        have := neighborhood fr p x y;omega
      have := shortRow ok fr hi a (by omega) (by omega) n (by omega);omega
    have := shortRow ok fr hi a (by omega) (by omega) m (by omega);omega
  intro d
  by_cases x : 1 ≤ (patch gs h).length
  · by_cases y : 1 ≤ (patch gs i).length
    · exact .inl (minimumSpread ok.1 fr p x y).1
    have := shortRow ok fr hi a (by omega) (by omega) n (by omega);omega
  have := shortRow ok fr hi a (by omega) (by omega) m (by omega);omega

theorem mixedNumbers {q l d a g : Nat} {F Z K s t : Int}
    (m : 4 ≤ q) (u : q ≤ 8) (p : l+d = q) (x : 1 ≤ d)
    (y : d ≤ 3 ∧ (d = 3 → q = 5)) (r : q = 8 → a ≤ 3)
    (f : F ≤ 7) (j : F+a+2 ≤ 21-(q:Int))
    (z : Z ≤ 3*(l:Int)) (w : Z ≤ 2*(l:Int)+a)
    (i : 204+s ≤ 10*(21-(q:Int))+2*F+2*Z+K+2*pairCost d)
    (c : 306+2*(a:Int)+t ≤ 18*(21-(q:Int))+3*Z+K+3*pairCost d)
    (k : K+g ≤ pairCost l) (nn : 0 ≤ s ∧ 0 ≤ t) (big : 6 ≤ a → 20 ≤ g)
    (test : splitTest l d a g s t) : False := by
  unfold splitTest at test
  have h : q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 := by omega
  have e : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl <;> rcases e with rfl|rfl|rfl <;>
    have tl := Nat.eq_sub_of_add_eq p <;> subst l <;>
    simp only [pairCost] at i c k <;> omega
end
end MC.Bridge
