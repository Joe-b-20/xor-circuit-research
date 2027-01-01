import ThreePaths
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles

private def tickets3 (a b c : Gate) : List (Nib × Mask) :=
  [(1,a.1),(1,a.2),(2,b.1),(2,b.2),(4,c.1),(4,c.2)]

private def sig3 (x y z : Mask) (i : Nat) : Nib :=
  (if x.getLsbD i then 1 else 0) ^^^ (if y.getLsbD i then 2 else 0) ^^^
    (if z.getLsbD i then 4 else 0)

private theorem ticketSig (a b c : Gate) (i : Nat) :
    TwoHoles.reads (atBit (tickets3 a b c) i) = sig3 (val a) (val b) (val c) i := by
  simp only [tickets3,TwoHoles.readHead,sig3,val,BitVec.getLsbD_xor,
    show TwoHoles.reads (atBit [] i) = 0 by rfl]
  bv_decide

/-- The four signatures occur already on stripe 2 for any ordered triple. -/
private theorem fourSigns3 {z : Mask}
    (mx : x ∈ primary (col 2)) (my : y ∈ primary (col 2)) (mz : z ∈ primary (col 2))
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ([3,5,6,7] : List Nib) ⊆ (axes 2).map (sig3 x y z) := by
  have test : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
      (primary (col 2)).all fun c => decide (a ≠ b → a ≠ c → b ≠ c →
        ([3,5,6,7] : List Nib) ⊆ (axes 2).map (sig3 a b c)) := by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp test x mx) y my) z mz) xy xz yz

/-- Three distinct exits cannot all have root classes agreeing on stripes 1 and 2.
    Only these three classes need to satisfy the agreement condition. -/
theorem threeDisagreeIf (p : Valid F)
    (reads2 : ∀ L : List (Nib × Mask), L.map Prod.snd = labels F →
      ∀ i ∈ axes 2, TwoHoles.reads (atBit L i) ∈ L.map Prod.fst)
    {a b c : Gate} (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F)
    (ab : val a ≠ val b) (ac : val a ≠ val c) (bc : val b ≠ val c)
    (h : ∀ g ∈ [a,b,c], ∀ x ∈ base F, ∀ y ∈ base F, key x = key g.1 → key y = key g.1 →
        (x ^^^ y) &&& TwoHoles.in12 = 0) : False := by
  have pairs (g : Gate) (u : g ∈ [a,b,c]) : g.1 ∈ wires F ∧ g.2 ∈ wires F ∧
        quiet g.1 ≠ true ∧ quiet g.2 ≠ true ∧ key g.1 = key g.2 := by
    apply fromExit p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at u
    rcases u with rfl|rfl|rfl <;> assumption
  have f := circuitForest p.ok.1 (List.Subset.refl (base F))
  have w : supported (tickets3 a b c) ((F.filter incoming).map val ++ base F) := by
    have t (g : Gate) (u : g ∈ [a,b,c]) :
        g.1 ∈ (F.filter incoming).map val ++ base F ∧
        g.2 ∈ (F.filter incoming).map val ++ base F := by
      obtain ⟨r,s,e,i,_⟩ := pairs _ u
      exact ⟨locate r e,locate s i⟩
    intro q j
    simp only [tickets3,List.mem_cons,List.not_mem_nil,or_false] at j
    rcases j with rfl|rfl|rfl|rfl|rfl|rfl
    · exact (t a (by simp)).1
    · exact (t a (by simp)).2
    · exact (t b (by simp)).1
    · exact (t b (by simp)).2
    · exact (t c (by simp)).1
    exact (t c (by simp)).2
  have e (g : Gate) (u : g ∈ [a,b,c]) := (pairs g u).2.2.2.2
  have bal : balanced (tickets3 a b c) := by
    intro x
    simp only [tickets3,observe,e a (by simp),e b (by simp),e c (by simp)]
    bv_decide
  have m : mass (tickets3 a b c) = 0 := by simp only [mass,tickets3,observe,if_true];decide
  have kn : known (tickets3 a b c) [] := by
    intro i v
    simp only [tickets3,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl <;> left <;> simp
  have keys : atKeys [a,b,c] (tickets3 a b c) := by
    intro i v
    simp only [tickets3,List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨a,by simp,rfl⟩
    · exact ⟨a,by simp,(e a (by simp)).symm⟩
    · exact ⟨b,by simp,rfl⟩
    · exact ⟨b,by simp,(e b (by simp)).symm⟩
    · exact ⟨c,by simp,rfl⟩
    exact ⟨c,by simp,(e c (by simp)).symm⟩
  obtain ⟨L,S,V,eq,sw,sb,sk,same,len,_,kv⟩ := traceThree f w bal m kn keys
  have vmax : V.length ≤ 3 := len
  have cheapSig (i : Nat) (mi : i ∈ axes 2) : cheap (sig3 (val a) (val b) (val c) i) V := by
    have r := sameReads same i
    rw [ticketSig] at r
    have sr := zeroAtKeys sw sb sk h i (List.mem_append.mpr (.inr mi))
    unfold atBit at r sr
    rw [List.filter_append,readsPlus,sr,zerosR] at r
    rw [← r]
    obtain ⟨t,j,et⟩ := List.mem_map.mp (reads2 L eq i mi)
    exact et ▸ kv _ j
  have pr {g : Gate} (mg : g ∈ exits2 F) : val g ∈ primary (col 2) :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp mg).2).1
  have four := fourSigns3 (pr ma) (pr mb) (pr mc) ab ac bc
  have sub : ([3,5,6,7] : List Nib) ⊆ V := by
    intro u mu
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp (four mu)
    have nd : ∀ k ∈ ([3,5,6,7] : List Nib), k ∉ ([0,1,2,4,8] : List Nib) := by decide
    exact (cheapSig i mi).resolve_left (nd _ mu)
  have le := subLen (show ([3,5,6,7] : List Nib).Nodup by decide) sub
  exact (show ¬4 ≤ 3 by decide) (Nat.le_trans le vmax)

theorem threeDisagree (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) (z : (F.filter aux2).length = 0)
    {a b c : Gate} (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F)
    (ab : val a ≠ val b) (ac : val a ≠ val c) (bc : val b ≠ val c)
    (h : ∀ g ∈ [a,b,c], ∀ x ∈ base F, ∀ y ∈ base F, key x = key g.1 → key y = key g.1 →
        (x ^^^ y) &&& TwoHoles.in12 = 0) : False := by
  exact threeDisagreeIf p (fun _ eq i mi => exactReadsMem p out num z eq i
    (List.mem_append.mpr (.inr mi))) ma mb mc ab ac bc h

#print axioms threeDisagree
end MC.Cut.Strip.Fold.Triad.Exterior
