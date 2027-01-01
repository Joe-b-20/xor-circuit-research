import JointPivot
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {I J : Word} {A B : Board} {D Q : List Gate} {j : Nat}
def low (x : Mask) := x &&& stripe 0
def units : Word := [1,0x100,0x10000,0x1000000]
def goals := primary (col 0)
def both : Word := [0x8181,0x810081,0x818100,0x81000081,0x81008100,0x81810000,0x81818181]
def diagIn (J : Word) := both.filter J.contains
def high (x : Mask) := x &&& stripe 7
def spans (J : Word) := (primary (col 1)).all fun x => (sums (J.map high)).contains (high x)

theorem diagonal (x : Mask) (u : residue 1 x = 0) (t : x &&& stripe 1 = 0) :
    x = 0 ∨ x ∈ both := by
  simp only [both,List.mem_cons,List.not_mem_nil,or_false]
  unfold residue diagWord prev stripe at *
  bv_decide

theorem pureHigh {x : Mask} (p : Pure x) (t : residue 1 x = 0) : high x = 0 := by
  by_cases m : nib 7 x = 0
  · have h := extract 7 (by decide) x 0 (m.trans (nib0 7).symm)
    simpa [high] using h
  have r := highOnly 1 x (p 7 (by decide) m) (.inl rfl)
  rw [r] at t
  simp [high,t]

theorem forceBasis (p : ∀ x ∈ I, Pure x) (q : Permits I (0::J) 1)
    (wf : containsAll (0::J) Q) (out : primary (col 1) ⊆ Q.map val ++ (0::J))
    (tight : L Kind.first (book 1 I) + Q.length ≤ 10) : spans (diagIn J) := by
  obtain ⟨C,E,f,_,v⟩ := factor wf out
  obtain ⟨W,b,c⟩ := eliminate (j:=1) (.inl rfl) p q f
  rw [show (col 1).length = 4 by rfl] at v
  have w : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  have u := rowSpan (j:=1) (.inl rfl) f.mat (stripe 7) ((diagIn J).map high) (by
    intro x m
    have h : residue 1 x = 0 := by simpa [w,Innovations.sums] using b x m
    have y := f.src m
    rcases q x y with i|i
    · rw [show x &&& stripe 7 = 0 from pureHigh (p _ i) h];exact Innovations.zero _
    rw [(freeAt (j:=1) (.inl rfl)).2.1] at i
    rcases diagonal x h i with rfl|d
    · simp;exact Innovations.zero _
    have a : x ≠ 0 := fun e => (show (0:Mask) ∉ both by decide) (e ▸ d)
    exact memberSum (List.mem_map.mpr ⟨x,List.mem_filter.mpr
      ⟨d,List.contains_iff_mem.mpr ((List.mem_cons.mp y).resolve_left a)⟩,rfl⟩))
  exact List.all_eq_true.mpr (fun _ m => List.contains_iff_mem.mpr (u _ m))

-- With one helper h, each possible triangle is represented by the other
-- nonzero-low vertex if unique, or the smaller of those two vertices.
def choices (S : Word) (h : Mask) := S.filter (fun y =>
  low y == low h || (S.contains (h ^^^ y) && decide (y < h ^^^ y)))
def good (S : Word) :=
  (S.map low).all (fun v => v != 0) && decide (S.map low).Nodup &&
  S.all fun x => decide ((S.filter (fun y => low y == low x)).length ≤ 1) && S.all fun y =>
    (x == y || low x != low y) &&
    !S.contains (x ^^^ y) && (low (x ^^^ y) == 0 || decide ((choices S (x ^^^ y)).length ≤ 2))
def eligible (E : Word) :=
  let T := E ++ goals
  decide (T.length = 7) && decide T.Nodup && T.all (fun x => !inputs.contains x) &&
    good (T ++ units)
def subsets : Word → List Word
  | [] => [[]]
  | a::L => let V := subsets L; V ++ V.map (a :: ·)
theorem containsFilter (L : Word) (f : Mask → Bool) : L.filter f ∈ subsets L := by
  induction L with
  | nil => simp [subsets]
  | cons a L ih =>
    rw [List.filter_cons,subsets];split
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))
    exact List.mem_append.mpr (.inl ih)

def bases := (subsets both).filter eligible
theorem checked : (subsets both).all (fun X =>
    !spans X || bases.any (fun E => E.all X.contains)) := by native_decide

theorem basis {J : Word} (t : spans (diagIn J)) :
    ∃ E : Word, E ⊆ J ∧ eligible E := by
  have q := List.all_eq_true.mp checked (diagIn J) (containsFilter _ _)
  simp only [t,Bool.not_true,Bool.false_or,List.any_eq_true,List.all_eq_true,
    List.contains_iff_mem] at q
  obtain ⟨E,c,e⟩ := q
  exact ⟨E,fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp (e _ m)).2,
    (List.mem_filter.mp c).2⟩
#print axioms MC.Cut.Strip.Joint.basis
end MC.Cut.Strip.Joint
