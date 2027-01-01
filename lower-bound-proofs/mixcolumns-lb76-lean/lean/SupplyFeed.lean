import SupplyErase
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Zones (feeds)
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G F : List Gate} {I J : Word} {x y z : Mask} {s : Dict}

def tests (d k : Nib) := even (d &&& k)
def candidates := ([1,2,3,4,5,6,7] : List Nib)

theorem separate : ∀ s : Dict, ¬ feeds s →
    candidates.any fun k =>
      (List.range 16).all (fun i => let x := BitVec.ofNat 4 i
        !(decide (inside x s) && even x) || tests x k) &&
      (primary (col 3)).any fun x => !tests (nib 2 x) k := by native_decide

theorem propagate (w : containsAll I G) (k : Nib) (z : ∀ x ∈ I, tests (nib 2 x) k) :
    ∀ x ∈ G.map val ++ I, tests (nib 2 x) k := by
  induction G with
  | nil => exact z
  | cons g G ih =>
    intro x m
    rcases List.mem_cons.mp m with rfl|v
    · have a := ih w.2.2 _ w.1
      have b := ih w.2.2 _ w.2.1
      rw [val,nibXor]
      unfold tests even at a b ⊢;bv_decide
    exact ih w.2.2 _ v

theorem need (w : containsAll I G) (r : ready I G) (p : basic I)
    (inside2 : ∀ x ∈ I, inside (nib 2 x) s)
    (limit : G.length ≤ 15 ∨ G.length ≤ 16 ∧ small I 7) : feeds s := by
  apply Classical.byContradiction; intro no
  obtain ⟨k,_,c⟩ := List.any_eq_true.mp (separate s no)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp c
  obtain ⟨x,m,d⟩ := List.any_eq_true.mp b
  let J := I.filter fun y => even (nib 2 y)
  have all : containsAll J G ∧ primary (col 3) ⊆ G.map val ++ J := by
    rcases limit with n|⟨n,h⟩
    · have v : ∀ F : List Gate, containsAll (I.filter clearAt) F → containsAll J F ∧
          F.map val ++ I.filter clearAt ⊆ F.map val ++ J := by
        have z : I.filter clearAt ⊆ J := by
          intro y u
          obtain ⟨l,t⟩ := List.mem_filter.mp u
          exact List.mem_filter.mpr ⟨l,(Bool.and_eq_true_iff.mp t).2⟩
        intro F
        induction F with
        | nil => exact fun _ => ⟨True.intro,z⟩
        | cons g F ih =>
          intro w
          obtain ⟨e,y⟩ := ih w.2.2
          exact ⟨⟨y w.1,y w.2.1,e⟩,List.cons_subset_cons _ y⟩
      obtain ⟨a,b⟩ := pureRun w r p n
      obtain ⟨u,v⟩ := v G a
      exact ⟨u,b.1.trans v⟩
    obtain ⟨f,o⟩ := restrictRun (J:=J) w r
      (fun _ l m => List.mem_filter.mpr ⟨m,(Bool.and_eq_true_iff.mp (List.all_eq_true.mp needed.1 _ l)).2⟩)
      (fun _ m u => List.mem_filter.mpr ⟨m,by rw [u.2];decide⟩)
      (fun _ v _ t u => List.mem_filter.mpr ⟨t,Classical.byContradiction (fun y => noOdd w r p h n t y _ v u)⟩)
    exact ⟨f,o.1⟩
  have ok : ∀ y ∈ J, tests (nib 2 y) k := by
    intro y u
    obtain ⟨l,e⟩ := List.mem_filter.mp u
    have t := List.all_eq_true.mp a (nib 2 y).toNat (List.mem_range.mpr (nib 2 y).isLt)
    simp only [(show ∀ x : Nib, BitVec.ofNat 4 x.toNat = x by decide) (nib 2 y),decide_eq_true (inside2 y l),e,Bool.and_true,
      Bool.not_true,Bool.false_or] at t
    exact t
  have pos := propagate all.1 k ok _ (all.2 m)
  rw [pos] at d;contradiction

def finish (S : Word) (d : Nat) :=
  ∃ H : List Gate, H.length ≤ d ∧ containsAll S H ∧ admits (H.map val ++ S)

theorem spend {S : Word} {d : Nat} (m : canPay S d) : finish S d := by
  rcases m with h|⟨n,x,u,y,v,h⟩
  · exact ⟨[],Nat.zero_le _,True.intro,h⟩
  exact ⟨[(x,y)],n,⟨u,v,True.intro⟩,h⟩

theorem appendRun {H : List Gate} (w : containsAll I G) (a : containsAll (G.map val ++ I) H) :
    containsAll I (H ++ G) := by
  induction H with
  | nil => exact w
  | cons g H ih =>
    have x := a.1
    have y := a.2.1
    refine ⟨?_,?_,ih a.2.2⟩
    · change g.1 ∈ (H ++ G).map val ++ I;rw [List.map_append,List.append_assoc];exact x
    change g.2 ∈ (H ++ G).map val ++ I;rw [List.map_append,List.append_assoc];exact y
end MC.Cut.Strip.Supply
