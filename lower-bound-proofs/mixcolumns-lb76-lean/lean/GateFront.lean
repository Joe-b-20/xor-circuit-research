import SeventhRank
import FlowChain
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {g : Gate}

open Triple
open Seventh (incoming)
def exterior (x : Mask) := x &&& (stripe 1 ||| stripe 2 ||| stripe 4 ||| stripe 5 ||| stripe 6)


private def source (g : Gate) := if quiet g.1 then exterior g.1 else exterior g.2

private def generators (F : List Gate) :=
  (F.filter incoming).map source

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem source_mem (m : g ∈ F) (q : incoming g) :
    source g ∈ Innovations.sums (generators F) :=
  generator (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,q⟩))

private theorem initial : inputs.all (fun x => quiet x || exterior x == 0) := by native_decide

/-- Every nonquiet wire projects into the span of the recorded sources.
Quiet wires are charged only on entry to an active gate. -/
private theorem propagation (p : Computes F) (m : x ∈ wires F) :
    quiet x ≠ true → exterior x ∈ Innovations.sums (generators F) := by
  apply ancestors (P := fun y =>
    quiet y ≠ true → exterior y ∈ Innovations.sums (generators F)) p.1 _ _ m
  · intro y my _ nq
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp initial _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  · intro g mg a b nq
    have one : quiet g.1 = true → quiet g.2 ≠ true := by
      intro m n
      apply nq
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at m n ⊢
      unfold val;bv_decide
    rw [show exterior (val g) = exterior g.1 ^^^ exterior g.2 by unfold exterior val; bv_decide]
    by_cases l : quiet g.1 = true
    · have w := source_mem mg (by simp [incoming,nq,l])
      rw [source,if_pos l] at w
      exact Innovations.add w (b (one l))
    by_cases r : quiet g.2 = true
    · have w := source_mem mg (by simp [incoming,nq,r])
      rw [source,if_neg l] at w
      exact Innovations.add (a l) w
    exact Innovations.add (a l) (b r)

variable {i : Nat} {u : Nib} {L : List Mask}
private def trace4 (m v : Nib) : Nib :=
  let a := m &&& v
  (a ^^^ (a >>> 1) ^^^ (a >>> 2) ^^^ (a >>> 3)) &&& 1

private def probe (i : Nat) (u : Nib) (x : Mask) := trace4 u (nib i x)

private theorem probeXor (i : Nat) (u : Nib) (x y : Mask) :
    probe i u (x ^^^ y) = probe i u x ^^^ probe i u y := by
  unfold probe
  rw [nibXor]
  unfold trace4
  unfold Nib at *
  bv_decide

private theorem probeSums (hz : ∀ y ∈ L, probe i u y = 0)
    (m : x ∈ Innovations.sums L) : probe i u x = 0 := by
  induction L generalizing x with
  | nil =>
    simp [Innovations.sums] at m
    rw [m,probe,nib0]
    unfold trace4
    bv_decide
  | cons a as ih =>
    have htail : ∀ y ∈ as, probe i u y = 0 := fun y my => hz y (List.mem_cons_of_mem _ my)
    rcases List.mem_append.mp m with l | r
    · exact ih htail l
    · obtain ⟨b,k,rfl⟩ := List.mem_map.mp r
      have hb : probe i u b = 0 := ih htail k
      rw [probeXor,hz a (by simp),hb]
      rfl

private def probes : List (Nat × Nib) :=
  positions.flatMap (fun j => (List.range 16).map (fun n => (j,BitVec.ofNat 4 n)))

/-- A nonzero linear functional for each row that vanishes on every later row. -/
private def triangular : List Mask → Bool
  | [] => true
  | x :: xs => probes.any (fun d =>
      probe d.1 d.2 x != 0 && xs.all (fun y => probe d.1 d.2 y == 0)) && triangular xs

private theorem independent (t : triangular L = true) : (Innovations.sums L).Nodup := by
  induction L with
  | nil => simp [Innovations.sums]
  | cons a as ih =>
    simp only [triangular,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
      beq_iff_eq,bne_iff_ne] at t
    obtain ⟨⟨d,_,nz,hz⟩,ht⟩ := t
    have nd := ih ht
    apply List.nodup_append.mpr
    refine ⟨nd,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj a).mp e)) nd
    · intro x mx y my eq
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp my
      have k := probeSums hz mx
      rw [eq,probeXor,probeSums hz mb] at k
      exact nz (by bv_decide)



/-- Four triples in stripe 1, four in stripe 4 and three independent
pairs each in stripes 2 and 6. -/
private def selected := primary (col 1) ++ primary (col 4) ++ (primary (col 3)).take 3 ++ (primary (col 7)).take 3

private theorem certificate :
    selected.length = 14 ∧ selected ⊆ outputs ∧
    selected.all (fun x => !quiet x) = true ∧
    triangular (selected.map exterior) = true := by native_decide

theorem fourteen (p : Computes F) : 14 ≤ (F.filter incoming).length := by
  obtain ⟨len,out,nq,t⟩ := certificate
  have nd := independent t
  have incl : Innovations.sums (selected.map exterior) ⊆ Innovations.sums (generators F) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p (p.2 _ (out m)) (by simpa using List.all_eq_true.mp nq x m)
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, len,
    generators, List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

open Innovations (sums)
variable {φ : Mask → Mask} {W : Word}

/-- All translates of L by members of W. -/
private def shifts : Word → Word → Word
  | [], _ => []
  | x :: xs, L => L.map (x ^^^ ·) ++ shifts xs L

private theorem sizeShifts (W : Word) : (shifts W L).length = W.length * L.length := by
  induction W with
  | nil => simp [shifts]
  | cons x xs ih => simp [shifts,ih,Nat.add_mul,Nat.add_comm]

private theorem shiftsMem (m : x ∈ shifts W L) :
    ∃ a ∈ W, ∃ b ∈ L, a ^^^ b = x := by
  induction W with
  | nil => simp [shifts] at m
  | cons a xs ih =>
    rcases List.mem_append.mp m with y | z
    · exact ⟨a,List.mem_cons_self,List.mem_map.mp y⟩
    obtain ⟨c,h,d,k,t⟩ := ih z
    exact ⟨c,List.mem_cons_of_mem _ h,d,k,t⟩

private theorem distinctShifts (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (nd : L.Nodup) (zero : ∀ x ∈ L, φ x = 0) (ind : (W.map φ).Nodup) :
    (shifts W L).Nodup := by
  induction W with
  | nil => simp [shifts]
  | cons a xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp ind
    apply List.nodup_append.mpr
    refine ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj a).mp e)) nd
    intro x mx y my eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mx
    obtain ⟨c,hc,d,hd,rfl⟩ := shiftsMem my
    have h := congrArg φ eq
    rw [lin,lin,zero b hb,zero d hd] at h
    exact miss (List.mem_map.mpr ⟨c,hc,by bv_decide⟩)

private theorem zeroSums (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (z : ∀ x ∈ L, φ x = 0) (m : x ∈ sums L) : φ x = 0 := by
  induction L generalizing x with
  | nil =>
    simp [Innovations.sums] at m
    rw [m]
    have a := lin 0 0
    rw [show (0 : Mask) ^^^ 0 = 0 by rfl] at a
    bv_decide
  | cons y ys ih =>
    have t : ∀ a ∈ ys, φ a = 0 := fun a ma => z a (List.mem_cons_of_mem _ ma)
    rcases List.mem_append.mp m with l | r
    · exact ih t l
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp r
    rw [lin,z _ List.mem_cons_self,ih t hb]
    rfl

theorem mapSums (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y) (L : Word) :
    (sums L).map φ = sums (L.map φ) := by
  induction L with
  | nil =>
    have a : φ 0 = 0 := zeroSums (L:=[]) lin (by simp) (Innovations.zero _)
    simp only [Innovations.sums,List.map_nil,List.map_cons,a]
  | cons y ys ih =>
    simp only [Innovations.sums,List.map_append,List.map_map,List.map_cons]
    rw [← ih,List.map_map]
    simp only [Function.comp_def,lin]

/-- What is left after taking the quotient by the fourteen required directions. -/
def tag (x : Mask) : Mask := (x &&& stripe 5) |||
  ((x ^^^ (x >>> 8) ^^^ (x >>> 16) ^^^ (x >>> 24)) &&& 0x44)

theorem tagX (x y : Mask) : tag (x ^^^ y) = tag x ^^^ tag y := by
  unfold tag stripe Mask at *;bv_decide

theorem tagExt (x : Mask) : tag (exterior x) = tag x := by
  unfold tag exterior stripe Mask at *;bv_decide

def boundary (F : List Gate) := sums ((generators F).map tag)

theorem zero (F : List Gate) : (0 : Mask) ∈ boundary F := Innovations.zero _

theorem plus {y : Mask} (a : x ∈ boundary F) (b : y ∈ boundary F) :
    x ^^^ y ∈ boundary F := Innovations.add a b

theorem seen (p : Computes F) (m : x ∈ wires F) (q : quiet x ≠ true) : tag x ∈ boundary F := by
  rw [boundary,← mapSums tagX,← tagExt x]
  exact List.mem_map_of_mem (propagation p m q)

/-- Includes the case of a cancellation back to a quiet value. -/
theorem touch (p : Computes F) (m : g ∈ F) (a : quiet g.1 ≠ true ∨ quiet g.2 ≠ true) :
    tag (val g) ∈ boundary F := by
  by_cases q : quiet (val g) = true
  · have e : quiet g.1 = quiet g.2 := by
      apply Bool.eq_iff_iff.mpr
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
      unfold val at q;bv_decide
    have l := allWires p.1 m (by simp [eqn] : g.1 ∈ eqn g)
    have r := allWires p.1 m (by simp [eqn] : g.2 ∈ eqn g)
    rw [val,tagX]
    have left : quiet g.1 ≠ true := a.elim id (fun j h => j (e.symm.trans h))
    exact plus (seen p l left) (seen p r (fun h => left (e.trans h)))
  exact seen p (List.mem_append_left _ (List.mem_map_of_mem m)) q

/-- Each distinct coset demands space above the full fourteen-dimensional base. -/
theorem capacity (p : Computes F) (sub : W ⊆ boundary F) (nd : W.Nodup) :
    W.length ≤ 2 ^ ((F.filter incoming).length - 14) := by
  obtain ⟨len,out,nq,t⟩ := certificate
  have inc : sums (selected.map exterior) ⊆ sums (generators F) := by
    apply Innovations.included
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact propagation p (p.2 _ (out mx)) (by simpa using List.all_eq_true.mp nq x mx)
  have z : ∀ y ∈ sums (selected.map exterior), tag y = 0 := by
    intro y my
    apply zeroSums tagX _ my
    have tab : (selected.map exterior).all (fun x => tag x == 0) := by native_decide
    exact fun x m => beq_iff_eq.mp (List.all_eq_true.mp tab x m)
  rw [boundary,← mapSums tagX] at sub
  have take : ∀ x, ∃ y, x ∈ W → y ∈ sums (generators F) ∧ tag y = x := by
    intro x
    by_cases h : x ∈ W
    · obtain ⟨y,r,e⟩ := List.mem_map.mp (sub h)
      exact ⟨y,fun _ => ⟨r,e⟩⟩
    exact ⟨0,fun m => (h m).elim⟩
  let pick := fun x => Classical.choose (take x)
  have spec (x) (m : x ∈ W) : pick x ∈ sums (generators F) ∧ tag (pick x) = x :=
    Classical.choose_spec (take x) m
  have n : ((W.map pick).map tag).Nodup := by
    rw [List.map_map,show W.map (tag ∘ pick) = W from
        List.map_congr_left (g:=id) (fun x m => (spec x m).2) |>.trans (List.map_id _)]
    exact nd
  have nds := distinctShifts tagX (independent t) z n
  have a : shifts (W.map pick) (sums (selected.map exterior)) ⊆ sums (generators F) := by
    intro x hx
    obtain ⟨u,mu,v,mv,rfl⟩ := shiftsMem hx
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mu
    exact Innovations.add (spec y my).1 (inc mv)
  have b := Sharing.length_le nds (fun _ hx => a hx)
  rw [sizeShifts,Innovations.sumsize,Innovations.sumsize,List.length_map,
    List.length_map,len,generators,List.length_map] at b
  have l := fourteen p
  apply (Nat.mul_le_mul_right_iff (by decide : 0 < 2^14)).mp
  rw [← Nat.pow_add,Nat.sub_add_cancel l]
  exact b

theorem rank (p : Computes F) (sub : W ⊆ boundary F) (nd : (sums W).Nodup) :
    14 + W.length ≤ (F.filter incoming).length := by
  have e := capacity p (Innovations.included sub) nd
  rw [Innovations.sumsize] at e
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  have := fourteen p
  omega

end MC.Cut.Strip.Fold.Triad.Exterior
