import Count
import CircuitSlots

/-! Unconditional rank bound on gates that introduce boundary directions.
Unlike the five-slot argument, this theorem starts at MC.Computes and
has no external rank or incidence hypotheses. -/
namespace MC.Innovations
open MC.Short
open MC.Sharing (core pairs)
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def special (t : Bool) : List Mask :=
  if t then [7,15,23,31].map Sharing.col
  else [1,3,4,9,11,12,17,19,20,25,27,28].map row

def initial (t : Bool) (x : Mask) : Mask :=
  (special t).zipIdx.foldl (fun a p => if p.1 == x then unit p.2 else a) 0

abbrev Tab := Std.HashMap Mask Mask
def table (t : Bool) : Tab :=
  let L := (core t).map (fun x => (x,initial t x))
  L.foldl (fun (M : Tab) a => L.foldl (fun M b =>
    let x := a.1 ^^^ b.1
    let s := a.2 ^^^ b.2
    L.foldl (fun M c => M.insert (x ^^^ c.1) (s ^^^ c.2)) (M.insert x s)) M) ∅

def lab (t : Bool) := let m := table t; fun x : Mask => m[x]?.getD 0

def sums : List Mask → List Mask
  | [] => [0]
  | u::us => let xs := sums us; xs ++ xs.map (u ^^^ ·)

def width (t : Bool) := if t then 4 else 12

/-- All data used by the proof, including independence of the outputs. -/
def check (t : Bool) :=
  let B := core t
  let P := pairs B
  let M := table t
  let L := fun x : Mask => M[x]?.getD 0
  let targets := (special t).map L
  inputs.all (fun x => L x == 0) &&
    (special t).all (fun x => B.contains x && oddMask x) &&
    decide (targets.length = width t) &&
    decide (sums targets).Nodup &&
    B.all (fun a => B.all (fun b => L (a ^^^ b) == L a ^^^ L b) &&
      P.all (fun p => L (a ^^^ p) == L a ^^^ L p))

theorem finite (t : Bool) : check t = true := by
  cases t <;> native_decide

theorem facts (t : Bool) :
    (∀ x ∈ inputs, lab t x = 0) ∧
    (∀ x ∈ special t, x ∈ core t ∧ oddMask x = true) ∧
    ((special t).map (lab t)).length = width t ∧
    (sums ((special t).map (lab t))).Nodup ∧
    ∀ a ∈ core t, (∀ b ∈ core t, lab t (a ^^^ b) = lab t a ^^^ lab t b) ∧
      (∀ p ∈ pairs (core t), lab t (a ^^^ p) = lab t a ^^^ lab t p) := by
  have h := finite t
  simp only [check,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
    List.contains_iff_mem, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem sumsize (L : List Mask) : (sums L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [sums,ih,Nat.pow_succ,Nat.mul_two]

theorem zero (L : List Mask) : 0 ∈ sums L := by
  induction L with
  | nil => simp [sums]
  | cons a as ih => exact List.mem_append.mpr (.inl ih)

theorem add {L : List Mask} {x y : Mask} (p : x ∈ sums L) (q : y ∈ sums L) :
    x ^^^ y ∈ sums L := by
  induction L generalizing x y with
  | nil => simp [sums] at p q; simp [sums,p,q]
  | cons a as ih =>
    simp only [sums,List.mem_append,List.mem_map] at p q ⊢
    rcases p with p | ⟨u,hu,rfl⟩ <;> rcases q with q | ⟨v,hv,rfl⟩
    · exact .inl (ih p q)
    · exact .inr ⟨_,ih p hv,by rw [← BitVec.xor_assoc, BitVec.xor_comm a x,BitVec.xor_assoc]⟩
    · exact .inr ⟨_,ih hu q,(BitVec.xor_assoc ..).symm⟩
    · left
      rw [BitVec.xor_comm a u,BitVec.xor_assoc,← BitVec.xor_assoc a a,BitVec.xor_self,
        BitVec.zero_xor]
      exact ih hu hv

theorem included {L T : List Mask} (h : ∀ x ∈ L, x ∈ sums T) : sums L ⊆ sums T := by
  induction L with
  | nil =>
    intro x m
    simp [sums] at m
    exact m.symm ▸ zero T
  | cons a as ih =>
    have sub := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    intro x m
    rcases List.mem_append.mp m with m|m
    · exact sub m
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
    exact add (h _ List.mem_cons_self) (sub hu)

variable {t : Bool} {x y z : Mask}
def known (t : Bool) (x : Mask) := oddMask x || (pairs (core t)).contains x

theorem even_known (k : known t x = true) (e : oddMask x = false) :
    x ∈ pairs (core t) := by simpa [known,e] using k

theorem pair_law (hx : x ∈ pairs (core t)) (hy : y ∈ pairs (core t))
    (hz : z ∈ pairs (core t)) (eq : x ^^^ y = z) :
    lab t x ^^^ lab t y = lab t z := by
  obtain ⟨a,ha,u⟩ := List.mem_flatMap.mp hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp u
  have f := (facts t).2.2.2.2
  have e : b ^^^ z = a ^^^ y := by
    rw [← eq, ← BitVec.xor_assoc b, BitVec.xor_comm a b, ← BitVec.xor_assoc]
    simp
  have p := congrArg (lab t) e
  rw [(f _ hb).2 z hz,(f _ ha).2 y hy] at p
  rw [(f _ ha).1 b hb,BitVec.xor_comm (lab t a),BitVec.xor_assoc,← p,
    ← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem edge_law (hz : z ∈ pairs (core t)) (eq : x ^^^ y = z)
    (free : fee (core t) x y = 0) : lab t x ^^^ lab t y = lab t z := by
  have f := (facts t).2.2.2.2
  simp [fee] at free
  by_cases h : x ∈ core t
  · have k := (f x h).2 _ hz
    rw [← eq,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,eq] at k
    rw [k,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · have k := (f y (free h)).2 _ hz
    rw [← eq,BitVec.xor_comm x y,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor,
      BitVec.xor_comm y x,eq] at k
    rw [k,BitVec.xor_comm (lab t y ^^^ lab t z),← BitVec.xor_assoc,BitVec.xor_self,
      BitVec.zero_xor]

theorem local_rule (a : known t x = true) (b : known t y = true)
    (c : known t (x ^^^ y) = true) (free : charge (core t) oddMask (x,y) = 0) :
    lab t x ^^^ lab t y = lab t (x ^^^ y) := by
  cases ex : oddMask x <;> cases ey : oddMask y <;>
    simp only [charge, val, ex, ey, Bool.false_eq_true,if_false,if_true] at free
  · exact pair_law (even_known a ex) (even_known b ey)
      (even_known c (by simp [odd_additive _ _,ex,ey])) rfl
  · have h := edge_law (x := y) (y := x ^^^ y) (even_known a ex) (by rw [BitVec.xor_comm x y,← BitVec.xor_assoc]; simp) free
    rw [← h,BitVec.xor_comm (lab t y ^^^ _),← BitVec.xor_assoc,BitVec.xor_self,
      BitVec.zero_xor]
  · have h := edge_law (x := x) (y := x ^^^ y) (even_known b ey) (by rw [← BitVec.xor_assoc]; simp) free
    rw [← h,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · exact edge_law (even_known c (by simp [odd_additive _ _,ex,ey])) rfl free

/-- Keep only gates with a tracked nonzero result. The result's label
must differ from the XOR of the two incoming labels, or an operand is an
even non-pair. In either case the gate must have two helper endpoints or
read at least one even non-pair. -/
def paid (t : Bool) (g : Gate) :=
  known t (val g) && lab t (val g) != 0 &&
    (!known t g.1 || !known t g.2 ||
      (lab t g.1 ^^^ lab t g.2 != lab t (val g)))

theorem paid_location {g : Gate} (p : paid t g = true) :
    known t (val g) = true ∧ (known t g.1 = false ∨ known t g.2 = false ∨
      charge (core t) oddMask g = 1) := by
  rcases g with ⟨x,y⟩
  simp only [paid,Bool.and_eq_true,Bool.or_eq_true,
    bne_iff_ne] at p
  refine ⟨p.1.1,?_⟩
  by_cases a : known t x = false
  · exact .inl a
  by_cases b : known t y = false
  · exact .inr (.inl b)
  right; right
  have e := (p.2.resolve_left (fun h => h.elim (fun u => a (by simpa using u)) (fun v => b (by simpa using v))))
  have nz : charge (core t) oddMask (x,y) ≠ 0 := fun h =>
    e (local_rule (by simpa using a) (by simpa using b) p.1.1 h)
  have le : charge (core t) oddMask (x,y) ≤ 1 := by
    unfold charge fee
    repeat' first | split | omega
  omega

def sources (t : Bool) (gs : List Gate) :=
  (gs.filter (paid t)).map (fun g => lab t (val g))

theorem flow {gs : List Gate} (wf : wellFormed gs = true) :
    ∀ u ∈ wires gs, known t u = true → lab t u ∈ sums (sources t gs) := by
  induction gs with
  | nil =>
    intro u hu _
    rw [(facts t).1 u hu]
    exact zero _
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,w⟩ := wf_cons.mp wf
    intro u hu k
    have prefixIn : sums (sources t gs) ⊆ sums (sources t (g::gs)) := by
      intro v hv
      by_cases p : paid t g = true
      · simpa only [sources,List.filter_cons,p,if_true,List.map_cons,sums] using
          (show v ∈ sums (sources t gs) ++ (sums (sources t gs)).map (lab t (val g) ^^^ ·)
            from List.mem_append.mpr (.inl hv))
      · simpa [sources,List.filter_cons,p] using hv
    rw [wires_cons] at hu
    rcases List.mem_cons.mp hu with rfl|old
    · by_cases p : paid t g = true
      · simp only [sources,List.filter_cons,p,if_true,List.map_cons,sums]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,zero _,BitVec.xor_zero⟩))
      by_cases h : lab t (val g) = 0
      · rw [h]; exact zero _
      simp [paid,k] at p
      specialize p h
      apply prefixIn
      rw [← p.2]
      exact add (ih w _ ha p.1.1) (ih w _ hb p.1.2)
    · exact prefixIn (ih w _ old k)

/-- There are enough gates of the indicated kind to generate every
special output label, even with arbitrary intermediate values. -/
theorem required {gs : List Gate} (wf : wellFormed gs = true)
    (out : core t ⊆ wires gs) :
    width t ≤ (gs.filter (paid t)).length := by
  obtain ⟨_,sp,w,nd,_⟩ := facts t
  have h : sums ((special t).map (lab t)) ⊆ sums (sources t gs) := by
    apply included
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    exact flow wf u (out (sp u hu).1) (by simp [known,(sp u hu).2])
  have le := Sharing.length_le nd (fun _ m => h m)
  rw [sumsize,sumsize,w,sources,List.length_map] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem twelve {gs : List Gate} (hc : Computes gs) :
    12 ≤ (gs.filter (paid false)).length := by
  apply required (t := false) hc.1
  intro x hx
  change x ∈ inputs ++ outputs at hx
  rcases List.mem_append.mp hx with i|m
  · exact List.mem_append.mpr (.inr i)
  · exact hc.2 x m

/-- Count a gate once if it reads a non-pair even signal and returns to
the tracked set. The helper-helper cost is counted separately. -/
def exits (t : Bool) (g : Gate) :=
  known t (val g) && (!known t g.1 || !known t g.2)

theorem split_count (t : Bool) (gs : List Gate) :
    (gs.filter (paid t)).length ≤ hh (core t) oddMask gs + (gs.filter (exits t)).length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have eq : hh (core t) oddMask (g::gs) =
        charge (core t) oddMask g + hh (core t) oddMask gs := rfl
    rw [eq,List.filter_cons,List.filter_cons]
    by_cases p : paid t g = true
    · have alt : charge (core t) oddMask g = 1 ∨ exits t g = true := by
        obtain ⟨k,h⟩ := paid_location p
        rcases h with a|b|c
        · exact .inr (by simp [exits,k,a])
        · exact .inr (by simp [exits,k,b])
        · exact .inl c
      rw [if_pos p]
      by_cases m : exits t g = true
      · rw [if_pos m,List.length_cons,List.length_cons]; omega
      · have := alt.resolve_right m
        rw [if_neg m,List.length_cons]; omega
    · rw [if_neg p]
      split
      · rw [List.length_cons]; omega
      · omega

theorem unrestricted {gs : List Gate} (hc : Computes gs) :
    12 ≤ hh (core false) oddMask gs + (gs.filter (exits false)).length :=
  Nat.le_trans (twelve hc) (split_count false gs)

#print axioms MC.Innovations.twelve
#print axioms MC.Innovations.paid_location
#print axioms MC.Innovations.unrestricted
end MC.Innovations
