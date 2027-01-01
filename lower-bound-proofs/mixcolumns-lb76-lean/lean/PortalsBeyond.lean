import PortalsMap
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

def Vanishes (F : List Gate) (r : Nat) (f : TestBit) (A : Mask) (a : Spot) :=
  a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ block a.1 = r ∧ label F f a.1 (val a.2) ∧
    revise F f A a.1 (val a.2) = 0

theorem vanishedUse (v : Vanishes F r f A a) (d : Sends F t a b') :
    revise F f A b'.1 (val a.2) = 0 ∧ label F f b'.1 (val a.2) := by
  have z := placedView _ (Lens.nonstage v.2.1) b'.1
  have y := movedLabel F f b'.1 (val a.2)
  rw [d.2.2.2.2] at z y
  have k := v.2.2.2.2
  rw [revise,z,y] at k
  exact ⟨k,y.symm.trans v.2.2.2.1⟩

theorem propagate (c : Picks F r f i g) (v : Vanishes F r f A a)
    (d : Sends F t a b') (y : b' ∈ arrivals F r) : Vanishes F r f A b' := by
  obtain ⟨m,u,z,k⟩ := arrival.mp y
  have n : f (signal F b') = false := by
    apply Bool.eq_false_iff.mpr;intro q
    have eq := c.only _ _ m u z q
    have p := d.2.2.2.1
    have b : b'.2 = g := congrArg Prod.snd eq
    obtain ⟨L,S,e⟩ := List.mem_iff_append.mp c.mem
    have w : wellFormed (g::S) := tailWF (A:=L) (by rw [←e];exact c.valid.ok.1)
    have fl : usedAt F i (val a.2) := seeChild c.valid c.use c.mem (b ▸ p)
    have l := (vanishedUse v d).2
    rw [show b'.1 = i from congrArg Prod.fst eq] at l
    have q : val a.2 ∈ wires S := by
      rw [b] at p
      rcases p with p|p <;> rw [p] <;> exact (by first | exact (wf_cons.mp w).1.1 | exact (wf_cons.mp w).1.2)
    have sub : S ⊆ F := by rw [e];exact fun _ t => List.mem_append_right _ (List.mem_cons_of_mem _ t)
    obtain ⟨j,h,jm,hc,dj,_,y⟩ := findInput c.valid c.lin (wf_cons.mp w).2 sub
      (List.mem_filter.mp c.use).1 q fl l
    have t' : h = g := congrArg Prod.snd (c.only _ _ (sub jm) hc (dj.trans c.loc) y)
    have nd := gatesND c.valid.fr
    rw [e,List.nodup_append] at nd
    exact (List.nodup_cons.mp nd.2.1).1 (t' ▸ jm)
  obtain ⟨o,h⟩ := vanishedUse v d
  have aux (x) (s : rawIn F b'.1 x ≠ 0) :
      label F f b'.1 x = false ∧ revise F f A b'.1 x = 0 := by
    obtain ⟨p,w⟩ := (rawCases c.valid (List.mem_filter.mp u).1 x).resolve_left s
    have l : rest b'.1 x = x := by simpa only [rawIn,if_pos p] using w
    refine ⟨by simp only [label,residue,if_pos p,c.lin.zero],?_⟩
    rw [noEffect c.lin p]
    unfold Flow.rest at l;bv_decide
  have r0 : rawIn F b'.1 (val a.2) = 0 := if_neg (Lens.nonstage v.2.1)
  refine ⟨m,u,z,?_⟩
  change f (Flow.incoming F b'.1 b'.2) = false at n
  rw [rule c.lin u,n,imageEq c.lin u n]
  unfold Flow.incoming at k
  rcases d.2.2.2.1 with e|e
  · rw [←e,r0] at k
    obtain ⟨w,b⟩ := aux b'.2.2 (by simpa using k)
    rw [←e,h,o,w,b];simp
  rw [←e,r0] at k
  obtain ⟨w,b⟩ := aux b'.2.1 (by simpa using k)
  rw [←e,h,o,w,b];simp

theorem beyond (c : Picks F r f i g) :
    ∃ b ∈ Lens.slots F, block b.1 = r ∧ b ∉ arrivals F r ∧
      ¬Flow.active F (revise F f (seeAt i (val g))) b.1 b.2 := by
  let A := seeAt i (val g)
  let P := fun h => ∃ j, Vanishes F r f A (j,h)
  obtain ⟨L,h,S,e,⟨j,v⟩,last⟩ := firstIn P F.reverse
    ⟨g,List.mem_reverse.mpr c.mem,i,c.mem,c.use,c.loc,c.start,c.killed⟩
  have w : F = S.reverse ++ h::L.reverse := by have := congrArg List.reverse e;simpa using this
  have nz : rest j (val h) ≠ 0 := by
    intro a
    have q : label F f j (val h) := v.2.2.2.1
    simp only [label,residue,if_neg (Lens.nonstage v.2.1),a,c.lin.zero,Bool.false_eq_true] at q
  obtain ⟨t,k⟩ := bitOf nz
  obtain ⟨a,b⟩ := restBit.mp k
  obtain ⟨y,d⟩ := successor (a:=(j,h)) c.valid (t:=t) ⟨v.1,v.2.1,a,b⟩
  refine ⟨y,slot d.1 d.2.1,(inRegion d).trans v.2.2.1,?_,?_⟩
  · intro m
    have y1 := laterChild c.valid w d.1 d.2.2.2.1
    exact last _ (List.mem_reverse.mp y1) ⟨y.1,propagate c v d m⟩
  have x := (vanishedUse v d).1
  unfold A at x
  rcases d.2.2.2.1 with z|z <;> rw [z] at x <;> simp [Flow.active,tax,x]

end
end MC.Cut.Strip.Portals
