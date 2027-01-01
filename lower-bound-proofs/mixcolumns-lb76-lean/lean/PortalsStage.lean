import PortalsPair
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem importedValue (p : Valid F) (m : a ∈ arrivals F r) (n : signal F a ∉ stage F) :
    signal F a = val a.2 ∧ a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F ∧
      seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1 := by
  obtain ⟨h,u,_,w⟩ := arrival.mp m
  have s := (List.mem_filter.mp u).1
  have e : Flow.incoming F a.1 a.2 = val a.2 := ((inCases p s a.2).resolve_left w).resolve_left n
  change Flow.incoming F a.1 a.2 ∉ stage F at n
  have z : a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F ∧ seeAt a.1 (val a.2) = 0 := by
    unfold Flow.incoming at n w e
    rcases rawCases p s a.2.1 with x|⟨l,x⟩ <;> rcases rawCases p s a.2.2 with y|⟨d,y⟩
    · simp [x,y] at w
    · exact (n (by simpa [x,y] using d)).elim
    · exact (n (by simpa [x,y] using l)).elim
    refine ⟨l,d,?_⟩
    rw [rawIn,if_pos l] at x
    rw [rawIn,if_pos d] at y
    unfold Flow.rest at x y
    rw [←Lens.linear];simp only [val,pairAt];bv_decide
  refine ⟨e,z.1,z.2.1,z.2.2,?_⟩
  intro d
  have t : a.1 = 1 ∨ a.1 = 4 := by simpa [dropHigh] using d
  have k : Lens.window a.1 &&& paidMask a.1 = paidMask a.1 := by
    rcases t with t|t <;> rw [t] <;> decide
  have l := z.2.2
  unfold seeAt at l
  have b := acceptAll h ((boxInfo _ _ F).1 z.1) ((boxInfo _ _ F).1 z.2.1) d
    (by bv_decide) p.ok.1 p.fr
  have y : privateAt F a.1 a.2 := (List.mem_filter.mp u).2
  simp [privateAt,b] at y

theorem equalStage (p : Valid F) (m : a ∈ arrivals F r) (u : d ∈ arrivals F r)
    (ne : a ≠ d) (v : signal F a = signal F d) : signal F a ∈ stage F := by
  apply Classical.byContradiction;intro n
  obtain ⟨x,_,_,_,l⟩ := importedValue p m n
  obtain ⟨y,_,_,_,h⟩ := importedValue p u (v ▸ n)
  obtain ⟨b,_,e,_⟩ := arrival.mp m
  obtain ⟨c,_,f,_⟩ := arrival.mp u
  have eq := sameGate p.fr c b (x.symm.trans (v.trans y))
  have z : a.1 ≠ d.1 := fun t => ne (Prod.ext t eq)
  rw [block,if_neg l] at e
  rw [block,if_neg h] at f
  exact z (e.trans f.symm)

theorem plainSub (p : Valid F) (r : Nat) : arrivals F r ⊆
    (Lens.slots F).filter (fun a => !(Flow.fee F (atBlock r) seeAt a.1 a.2)) := by
  intro a u
  obtain ⟨m,y,d,w⟩ := arrival.mp u
  obtain ⟨t,h⟩ := bitOf w
  exact lossMem (List.mem_filter.mp u).1 d (by
    rw [activeView];simp [lostEntry p ((portBit p m y).mp h)])

theorem paid (p : Valid F) (v : due F r ≤ (arrivals F r).length)
    (u : a.2 ∈ F) (d : a.1 ∈ usesAt F a.2)
    (k : block a.1 = r) (z : ¬active F seeAt a.1 a.2) : a ∈ arrivals F r := by
  apply Classical.byContradiction;intro n
  have le : (a :: arrivals F r).length ≤ loss F (atBlock r) seeAt :=
    subLen (List.nodup_cons.mpr ⟨n,(slotsDistinct p).filter _⟩)
      (List.cons_subset.mpr ⟨lossMem (b:=a) (slot u d) k z,plainSub p r⟩)
  rw [List.length_cons] at le;unfold due at v;omega

end
end MC.Cut.Strip.Portals
