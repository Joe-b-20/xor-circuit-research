import ReplayCut
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical
/-- Omit the non-full views of every repeatedly charged wire. -/
def hidden (F : List Gate) : Selection :=
  fun x y => y ≠ x ∧ ∃ h ∈ Routes.shared F, val h = x

theorem allRepeats (q : Exact F T r) :
    repeats F ≤ lossCount F (hidden F) := by
  rw [← q.number]
  let S := (slots F).filter (fun a => decide (omitted (hidden F) a.1 a.2))
  have u : Routes.shared F ⊆ S.map Prod.snd := by
    intro g m
    obtain ⟨a,b⟩ := sharedMem.mp m
    obtain ⟨i,j,v⟩ := orient q a b
    have n : seeAt i (val g) ≠ val g := by
      intro e
      exact q.nz (by rw [←v.2.2.2.2.2.1,Flow.rest,e];simp)
    exact List.mem_map.mpr ⟨(i,g),List.mem_filter.mpr
      ⟨slot a v.2.2.1,decide_eq_true (show omitted (hidden F) i g from ⟨n,g,m,rfl⟩)⟩,rfl⟩
  have k := subLen ((gatesND q.valid.fr).filter _) u
  rw [List.length_map] at k
  exact k

theorem hiddenPart (q : Exact F T r) (s : i ∈ positions) (u : usedAt F i (val h))
    (a : h ∈ Routes.shared F) (d : seeAt i (val h) ≠ val h) :
    Flow.rest i (val h) = T := by
  obtain ⟨m,e⟩ := sharedMem.mp a
  have w := q.narrow i s trivial _ (tailVal (List.mem_map_of_mem m)) u (Lens.offStage e)
  exact w.resolve_left (by intro c;apply d;unfold Flow.rest at c;bv_decide)

/-- Any non-omitted consumer of an omitted value is reading a tip.
A shared child already exhausts the unique use in this view. -/
theorem lastRead (q : Exact F T r) (m : g ∈ F) (u : i ∈ usesAt F g)
    (y : ¬omitted (hidden F) i g) (a : h ∈ Routes.shared F)
    (ch : Child h g) (d : seeAt i (val h) ≠ val h) :
    seeAt i (val h) ∈ limits F T := by
  obtain ⟨l,b⟩ := sharedMem.mp a
  have s := (List.mem_filter.mp u).1
  obtain ⟨w,z⟩ := q.valid.closed _ m _ s (used u)
  have v : usedAt F i (val h) := by
    rcases ch with c|c <;> rw [c] <;> assumption
  have part := hiddenPart q s v a d
  have n : ¬outgoing F h := by
    rintro ⟨k,j,f⟩
    obtain ⟨t,bit⟩ := bitOf q.nz
    obtain ⟨o,e⟩ := sharedMem.mp j
    have a1 : awayAt i t := (restBit.mp
      (show (Flow.rest i (val h)).getLsbD t by rw [part];exact bit)).1
    obtain ⟨eq,bit'⟩ := exclusive q bit l b o e f m u a1 ch
    apply y
    refine ⟨?_,k,j,congrArg val eq.symm⟩
    rw [eq];exact fun c => Trail.visible c bit' a1
  refine List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨a,decide_eq_true n⟩,?_⟩
  unfold Flow.rest at part
  bv_decide

theorem enoughTips (q : Exact F T r) (v : stage F ⊆ stage H)
    (c : limits F T ⊆ (0:Mask)::stage H) : BoundarySupply F H (hidden F) := by
  refine ⟨v,fun _ _ _ _ h => h.1 rfl,?_⟩
  rintro g m i u n x l ⟨a,h,b,rfl⟩
  exact c (lastRead q m u n b l a)

/-- The cost is the price of the joint tip supply. All the interior
views disappear, regardless of the number of repeated gates. -/
theorem tipPrice (q : Exact F T r) (w : wellFormed H) (f : Fresh H)
    (v : stage F ⊆ stage H) (c : limits F T ⊆ (0:Mask)::stage H)
    (l : kept H ≤ kept F + t) :
    88 + Routes.absent F ≤ F.length + t := by
  have a := physical q.valid w f (enoughTips q v c) l
  have := allRepeats q
  omega

end
end MC.Cut.Strip.Replay
