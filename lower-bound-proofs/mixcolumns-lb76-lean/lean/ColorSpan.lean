import TightForward
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 2700000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h e b : Mask} {L K H : Word}

def ink (t : Bool) (x : Mask) := project t (lab t x)
def bills (t : Bool) (gs : List Gate) := (absent t gs).flatMap (bill t)
def request (t : Bool) (gs : List Gate) (h e : Mask) :=
  ink t (h ^^^ e) ^^^ paint t gs e
def Covers (t : Bool) (gs : List Gate) (L : Word) (h : Mask) :=
  ∃ c : Mask, ∀ e ∈ missLinks t gs h, c ^^^ request t gs h e ∈ sums L

theorem Covers.more (i : Covers t gs L h) (k : sums L ⊆ sums K) : Covers t gs K h := by
  obtain ⟨c,p⟩ := i
  exact ⟨c,fun x m => k (p x m)⟩

theorem appL (L K : Word) : sums L ⊆ sums (L ++ K) :=
  included fun _ i => memberSum (List.mem_append.mpr (.inl i))
theorem appR (L K : Word) : sums K ⊆ sums (L ++ K) :=
  included fun _ i => memberSum (List.mem_append.mpr (.inr i))

theorem anchor (a : h ∈ anchors t gs) (m : e ∈ missLinks t gs h) :
    ink t h ^^^ request t gs h e ∈ sums (bills t gs) := by
  obtain ⟨i,b,mb,g,_,p⟩ := linkMem.mp m
  have u := fundedEdge (Or.inr a) mb (List.mem_filter.mp i).1 (eqn_xor p)
  have v := eqn_xor (p.trans (.swap _ _ _))
  simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,
    oddPaint t gs (helperOk (List.mem_filter.mp a).1).2,oddPaint t gs (boundary_odd t _ mb)] at u
  unfold request
  rw [← v];exact u

theorem anchored (a : h ∈ anchors t gs) (sub : sums (bills t gs) ⊆ sums L) :
    Covers t gs L h := ⟨ink t h,fun _ m => sub (anchor a m)⟩

theorem pairInk (i : b ∈ core t) (j : e ∈ listed t gs) :
    ink t (b ^^^ e) = ink t b ^^^ paint t gs e := by
  have ne : e ∉ absent t gs := by simp [absent,j]
  rw [paint,if_neg ne,ink,((facts t).2.2.2.2 _ i).2 _ (listedPair j),projAdd];rfl

theorem boundaryEq {g : Gate} (i : g ∈ gs) (a : bb t g = true) :
    ∃ x ∈ core t, ∃ y ∈ core t, ∃ z ∈ listed t gs, (eqn g).Perm [x,y,z] := by
  have m : label g ∈ listed t gs :=
    List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨i,a⟩,rfl⟩
  simp only [bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB] at a
  have oe : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  rcases a with (⟨p,q⟩|⟨p,q⟩)|⟨p,q⟩
  · refine ⟨_,p,_,q,_,m,?_⟩
    simp [eqn,label,boundary_odd _ _ p,boundary_odd _ _ q]
  · have l := boundary_odd _ _ p
    have r := boundary_odd _ _ q
    rw [oe,l] at r
    have n : oddMask g.2 = false := by simpa using r
    refine ⟨_,p,_,q,_,m,?_⟩
    rw [label,if_pos l,if_neg (by simp [n])]
    exact .cons _ (.swap _ _ _)
  have l := boundary_odd _ _ p
  have r := boundary_odd _ _ q
  rw [oe,l] at r
  have n : oddMask g.1 = false := by simpa using r
  refine ⟨_,p,_,q,_,m,?_⟩
  rw [label,if_neg (by simp [n])]
  exact (List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))

def tax (t : Bool) (g : Gate) := ee g + (Short.charge (core t) oddMask g : Int)
theorem taxNonneg (t : Bool) (g : Gate) : 0 ≤ tax t g := by unfold tax ee;split <;> omega

theorem coloring (wf : wellFormed gs) (sub : sums (bills t gs) ⊆ sums L)
    (all : ∀ h ∈ helpers t gs, rCount t gs h = 0 → Covers t gs L h) :
    ∃ C : Mask → Mask, (∀ b ∈ core t, C b = ink t b) ∧
      ∀ g ∈ gs, tax t g < 1 → xx ((eqn g).map C) ∈ sums L := by
  let darkH := fun x => x ∈ helpers t gs ∧ rCount t gs x = 0
  have has (x) (m : darkH x) := all x m.1 m.2
  let C : Mask → Mask := fun x => if i : darkH x then (has x i).choose else paint t gs x
  have bc (x) (m : x ∈ core t) : C x = ink t x := by
    have n : ¬ darkH x := fun i => (helperOk i.1).1 m
    simp only [C,dif_neg n,oddPaint t gs (boundary_odd t x m),ink]
  have ec (x) (m : oddMask x = false) : C x = paint t gs x := by
    have n : ¬ darkH x := fun i => by have := (helperOk i.1).2;rw [m] at this;contradiction
    exact dif_neg n
  refine ⟨C,bc,?_⟩
  intro g mg low
  by_cases a : bb t g = true
  · obtain ⟨x,mx,y,my,z,mz,p⟩ := boundaryEq mg a
    rw [xx_perm (p.map C)]
    simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,
      bc x mx,bc y my,ec z (listedEven mz)]
    rw [eqn_xor p,pairInk my mz,BitVec.xor_self];exact zero _
  obtain ⟨x,z,nx,ox,oz,y,my,p⟩ := (mixed_or_paid t g).resolve_left (by
    simp [counted,a]; unfold tax at low;omega)
  have mx : x ∈ helpers t gs := by
    have w := allWires wf mg (p.mem_iff.mpr (by simp : x ∈ [x,y,z]))
    have d : x ∈ gs.map val := (List.mem_append.mp w).resolve_right
      (fun m => nx (List.mem_append.mpr (.inl m)))
    simp [helpers,oddResults,d,ox,nx]
  have link : Touch gs (core t) x z := ⟨y,my,g,mg,p⟩
  rw [xx_perm (p.map C)]
  simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,
    bc y my,ec z oz]
  by_cases dz : darkH x
  · have nz : z ∉ listed t gs := fun m => by
      have w : z ∈ repLinks t gs x := linkMem.mpr ⟨m,link⟩
      exact (Nat.ne_of_gt (List.length_pos_of_mem w)) dz.2
    have u := evenMem t (allWires wf mg (p.mem_iff.mpr (by simp : z ∈ [x,y,z]))) oz
    have j : z ∈ missLinks t gs x := linkMem.mpr ⟨List.mem_filter.mpr ⟨u,by simp [nz]⟩,link⟩
    rw [eqn_xor (p.trans (.swap _ _ _))]
    simp only [C,dif_pos dz]
    exact (has x dz).choose_spec z j
  have cx : C x = ink t x := by simp only [C,dif_neg dz,oddPaint t gs ox,ink]
  rw [cx]
  by_cases j : z ∈ listed t gs
  · rw [eqn_xor p,pairInk my j,BitVec.xor_self];exact zero _
  have az : x ∈ anchors t gs := List.mem_filter.mpr ⟨mx,decide_eq_true
    (Nat.pos_of_ne_zero fun k => dz ⟨mx,k⟩)⟩
  have u := evenMem t (allWires wf mg (p.mem_iff.mpr (by simp : z ∈ [x,y,z]))) oz
  have k : z ∈ missLinks t gs x := linkMem.mpr ⟨List.mem_filter.mpr ⟨u,by simp [j]⟩,link⟩
  rw [eqn_xor (p.trans (.swap _ _ _))]
  exact sub (anchor az k)
end
end MC.Dense
