import StripPack
namespace MC.Cut.Strip.Back
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind
set_option maxHeartbeats 3000000
set_option maxRecDepth 7300
variable {W : Nat → Dict} {q : Nat → Nat} {p : Nat}

def Tight (W : Nat → Dict) (q : Nat → Nat) (j : Nat) :=
  Full W j (q j) ∧ Equal (W j) (W (prev j)) (q j) (feeExtra j)

theorem listed {x : Dict} (t : x ∈ labels) : x ∈ nearSet :=
  List.mem_append.mpr (.inl t)

theorem noOne (z : ∀ j ∈ positions, j ≠ 1 ∧ prev j ≠ 1 → Tight W q j)
    (endCost : L diag (W 0) = cost (W 0)) : False := by
  obtain ⟨⟨_,⟨a⟩⟩,u⟩ := z 0 (by decide) (by decide)
  have l7 : W 7 ∈ nearSet := last a u endCost
  obtain ⟨⟨_,⟨b⟩⟩,v⟩ := z 7 (by decide) (by decide)
  have l6 : W 6 ∈ labels := (move b v l7).1
  obtain ⟨⟨_,⟨c⟩⟩,w⟩ := z 6 (by decide) (by decide)
  have l5 : W 5 ∈ labels := (move c w (listed l6)).1
  obtain ⟨⟨_,⟨d⟩⟩,y⟩ := z 5 (by decide) (by decide)
  have l4 : W 4 ∈ labels := (move d y (listed l5)).1
  obtain ⟨⟨r,⟨f⟩⟩,s⟩ := z 4 (by decide) (by decide)
  obtain ⟨l3,rr⟩ := move f s (listed l4)
  obtain ⟨⟨t,⟨g⟩⟩,i⟩ := z 3 (by decide) (by decide)
  have tt := (move g i (listed l3)).2
  obtain ⟨_,j,k⟩ := links f s
  obtain ⟨m,_,n⟩ := links g i
  obtain ⟨o,a7⟩ := k (by decide)
  have hh := (List.mem_append.mp l7).resolve_right (a7 rr)
  have nn := (n (by decide)).1
  exact noSquare _ hh _ tt (allowed (b:=true) hh tt nn) _ l3
    (allowed (b:=false) l3 tt m) _ rr (allowed (b:=true) l3 rr j) (allowed (b:=true) hh rr o)

theorem noFour (z : ∀ j ∈ positions, j ≠ 4 ∧ prev j ≠ 4 → Tight W q j)
    (endCost : L diag (W 3) = cost (W 3)) : False := by
  obtain ⟨⟨_,⟨a⟩⟩,u⟩ := z 3 (by decide) (by decide)
  have l2 : W 2 ∈ nearSet := last a u endCost
  obtain ⟨⟨_,⟨b⟩⟩,v⟩ := z 2 (by decide) (by decide)
  have l1 : W 1 ∈ labels := (move b v l2).1
  obtain ⟨⟨r,⟨f⟩⟩,s⟩ := z 1 (by decide) (by decide)
  obtain ⟨l0,rr⟩ := move f s (listed l1)
  obtain ⟨⟨t,⟨g⟩⟩,i⟩ := z 0 (by decide) (by decide)
  obtain ⟨l7,tt⟩ := move g i (listed l0)
  obtain ⟨_,j,k⟩ := links f s
  obtain ⟨m,n,_⟩ := links g i
  have o := (k (by decide)).1
  exact noSquare _ l7 _ tt (allowed (b:=true) l7 tt n) _ l0
    (allowed (b:=false) l0 tt m) _ rr (allowed (b:=true) l0 rr j) (allowed (b:=true) l7 rr o)
end MC.Cut.Strip.Back
