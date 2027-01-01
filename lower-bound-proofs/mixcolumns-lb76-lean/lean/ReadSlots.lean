import TinyTest
namespace MC.Distance
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def Atom (v z : Mask) :=
  ∃ x y, mix x ^^^ y = v ∧ wt x + wt y ≤ 1 ∧ z = stamp x

attribute [local irreducible] mix wt MC.Sharing.col stamp
theorem atoms : (∀ v ∈ inputs, Atom v 0) ∧
    (∀ v ∈ core true, ∃ z, Atom v z) ∧
    (∀ w ∈ ([32,96,128] : Word), ∃ v ∈ core true, Atom v w) := by
  have c : (inputs.all (fun v => mix 0 ^^^ v == v && decide (wt 0 + wt v ≤ 1)) &&
      (List.range 32).all (fun i => mix (unit i) ^^^ 0 == col i && decide (wt (unit i) + wt 0 ≤ 1)) &&
      ([32,96,128] : Word).all (fun w => (List.range 32).any fun i => w == stamp (unit i))) = true := by
    native_decide
  simp only [List.all_eq_true,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at c
  obtain ⟨⟨a,b⟩,d⟩ := c
  have t0 : (0 : Mask) = stamp 0 := by native_decide
  have inA : ∀ v ∈ inputs, Atom v 0 := fun v m => ⟨0,v,(a v m).1,(a v m).2,t0⟩
  refine ⟨inA,?_,?_⟩
  · intro v m
    change v ∈ inputs ++ (List.range 32).map col at m
    rcases List.mem_append.mp m with h|h
    · exact ⟨_,inA _ h⟩
    change v ∈ (List.range 32).map col at h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨stamp (unit i),unit i,0,(b i hi).1,(b i hi).2,rfl⟩
  intro w mw
  obtain ⟨i,hi,e⟩ := d w mw
  have mem : col i ∈ (List.range 32).map col := List.mem_map.mpr ⟨i,hi,rfl⟩
  have bnd : col i ∈ inputs ++ (List.range 32).map col := List.mem_append.mpr (.inr mem)
  exact ⟨col i,bnd,
    unit i,0,(b i hi).1,(b i hi).2,e⟩

theorem simple (S : Word) (x y : Mask) (l : wt x + wt y ≤ 2) :
    Rep S (mix x ^^^ y) (stamp x) := by
  refine ⟨0,by decide,x,y,?_,l,?_⟩
  · simp [eval,atBit]
  · simp

theorem atomic (S : Word) {v z : Mask} (a : Atom v z) : Rep S v z := by
  obtain ⟨x,y,rfl,n,rfl⟩ := a
  exact simple S _ _ (by omega)

theorem pairRep (S : Word) {a b u v : Mask} (h : Atom a u) (k : Atom b v) :
    Rep S (a ^^^ b) (u ^^^ v) := by
  obtain ⟨x,y,rfl,d,rfl⟩ := h
  obtain ⟨r,s,rfl,e,rfl⟩ := k
  have p := simple S (x ^^^ r) (y ^^^ s) (by have := sub x r;have := sub y s;omega)
  rw [stampAdd,mixAdd] at p
  rwa [show mix x ^^^ y ^^^ (mix r ^^^ s) = mix x ^^^ mix r ^^^ (y ^^^ s) by ac_rfl]

theorem blockValue {S : Word} {f : Test} (len : S.length ≤ 5) (ad : Additive f) (ok : Good S f)
    {x : Mask} {i : Bool} (h : Block (core true) S (choose S f) x i) :
    ∃ z, Rep S x z ∧ i = f z := by
  cases h with
  | empty => exact ⟨_,neutral S,(Mark.addZero ad).symm⟩
  | slot m =>
    obtain ⟨z,e⟩ := hasSlot len m
    exact ⟨_,e,chosen ad ok e⟩
  | pair a b =>
    obtain ⟨_,u⟩ := atoms.2.1 _ a
    obtain ⟨_,v⟩ := atoms.2.1 _ b
    exact ⟨_,pairRep S u v,by rw [chosen ad ok (atomic S u),chosen ad ok (atomic S v),ad]⟩

def coordinates : Word := [1,2,4,8,16,32,64,128]
theorem vanish {S : Word} {f : Test} (h : ShortSystem true S) (len : S.length ≤ 5)
    (ad : Additive f) (ok : Good S f) : Zero f coordinates := by
  have agrees : Agrees (core true) S (choose S f) := by
    intro _ _ _ _ _ _ a b c eq
    obtain ⟨_,pa,rfl⟩ := blockValue len ad ok a
    obtain ⟨_,pb,rfl⟩ := blockValue len ad ok b
    obtain ⟨_,pc,rfl⟩ := blockValue len ad ok c
    exact triple ad ok pa pb pc eq
  have zi : Zero (choose S f) inputs := by
    intro v m
    rw [chosen ad ok (atomic S (atoms.1 _ m)),Mark.addZero ad]
  have zv := h.2 _ agrees zi
  have slot (i : Nat) (u : i < 5) : f (unit i) = false := by
    have a := slotRep S i u
    rw [← chosen ad ok a]
    cases v : S[i]? with
    | none =>
      rw [entry,v];exact (chosen ad ok (neutral S)).trans (Mark.addZero ad)
    | some x =>
      rw [entry,v];exact zv x (List.mem_append.mpr (.inr (List.mem_iff_getElem?.mpr ⟨i,v⟩)))
  have top (z : Mask) (m : z ∈ ([32,96,128] : Word)) : f z = false := by
    obtain ⟨v,hv,p⟩ := atoms.2.2 _ m
    rw [← chosen ad ok (atomic S p)]
    exact zv _ (List.mem_append.mpr (.inl hv))
  intro z hz
  simp only [coordinates,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slot 0 (by decide)
  · exact slot 1 (by decide)
  · exact slot 2 (by decide)
  · exact slot 3 (by decide)
  · exact slot 4 (by decide)
  · exact top _ (by decide)
  · rw [show (64 : Mask) = 32 ^^^ 96 by decide,ad,top 32 (by decide),top 96 (by decide)];rfl
  exact top _ (by decide)
end MC.Distance
