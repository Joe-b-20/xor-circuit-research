import RowSupport
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles
variable {a b c d : Gate} {K J t u : Mask}

private def conflicts (x y : Mask) (p q : Bool) (i : Nat) : Bool :=
  let r := x.getLsbD i
  let s := y.getLsbD i
  (r || s) && ((r != p) || (s != q))

/-- In any partition of the four output rows into two pairs, no choice
of one allowed nonzero signature per pair succeeds at all eight bits. -/
private theorem pairedConflict {w z : Mask} (hx : x ∈ primary (col 2)) (hy : y ∈ primary (col 2))
    (hw : w ∈ primary (col 2)) (hz : z ∈ primary (col 2))
    (nd : [x,y,w,z].Nodup) (p q r s : Bool) :
    ∃ i ∈ axes8, conflicts x y p q i ∧ conflicts w z r s i := by
  have table : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
      (primary (col 2)).all fun c => (primary (col 2)).all fun d =>
        decide ([a,b,c,d].Nodup → ∀ e f g h : Bool,
          (axes8.any fun i => conflicts a b e f i && conflicts c d g h i) = true) :=
    by native_decide
  have z := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp table _ hx) _ hy) _ hw) _ hz) nd p q r s
  simpa only [List.any_eq_true,Bool.and_eq_true_iff] using z

def singleAt (F : List Gate) (K t : Mask) :=
  ∀ x ∈ base F, ∀ y ∈ base F, key x = K → key y = K →
    (x ^^^ y) &&& in12 ≠ 0 → (x ^^^ y) &&& in12 = t

theorem singleRow (p : Valid F) (ma : a ∈ exits2 F)
    (ka : key a.1 = K) (hK : singleAt F K t) :
    ∃ q : Bool, ∀ i ∈ axes8, (val a).getLsbD i ≠ (q && t.getLsbD i) → entryBit F K i := by
  obtain ⟨x,mx,y,my,hx,hy,f⟩ := keyExit p ma
  rw [ka] at hx hy f
  by_cases e : (x ^^^ y) &&& in12 = 0
  · refine ⟨false,?_⟩
    intro i mi ne
    have g := congrArg (fun x : Mask => x.getLsbD i) e
    simp only [bitOn12 mi] at g
    apply f
    rw [g]
    simpa using ne
  refine ⟨true,?_⟩
  intro i mi ne
  have g := congrArg (fun x : Mask => x.getLsbD i) (hK x mx y my hx hy e)
  simp only [bitOn12 mi] at g
  apply f
  rw [g]
  exact ne

private theorem pairEntries (p : Valid F) (ma : a ∈ exits2 F) (mb : b ∈ exits2 F)
    (ka : key a.1 = K) (kb : key b.1 = K) (hK : singleAt F K t) :
    ∃ q r : Bool, ∀ i ∈ axes8, conflicts (val a) (val b) q r i → entryBit F K i := by
  obtain ⟨q,hq⟩ := singleRow p ma ka hK
  obtain ⟨r,hr⟩ := singleRow p mb kb hK
  refine ⟨q,r,?_⟩
  intro i mi e
  by_cases v : (val a).getLsbD i = (q && t.getLsbD i)
  · apply hr _ mi
    intro w
    unfold conflicts at e
    simp [v,w] at e
    cases h : t.getLsbD i <;> simp [h] at e
  exact hq _ mi v

theorem noPairSplit (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F) (md : d ∈ exits2 F)
    (nd : [val a,val b,val c,val d].Nodup)
    (ka : key a.1 = K) (kb : key b.1 = K) (kc : key c.1 = J) (kd : key d.1 = J)
    (ne : K ≠ J) (hK : singleAt F K t) (hJ : singleAt F J u) : False := by
  have rowv {g : Gate} (m : g ∈ exits2 F) : val g ∈ primary (col 2) :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  obtain ⟨q,r,f⟩ := pairEntries p ma mb ka kb hK
  obtain ⟨s,w,h⟩ := pairEntries p mc md kc kd hJ
  obtain ⟨i,m,j,l⟩ := pairedConflict (rowv ma) (rowv mb) (rowv mc) (rowv md) nd q r s w
  exact ne (separate (uniqueInput p out num z) m (f i m j) (h i m l))

/-- All pairs of roots differing on stripes 1 and 2 occur at this key. -/
def onlyAt (F : List Gate) (K : Mask) :=
  ∀ x ∈ base F, ∀ y ∈ base F, key x = key y →
    (x ^^^ y) &&& in12 ≠ 0 → key x = K

theorem twoRepeatOnlyAt (n : effective F = 2) (no : ¬∃ t, singleAt F K t) : onlyAt F K := by
  obtain ⟨A,B,u,v,h⟩ := twoRepeatProfile n
  have eq : A = B := by
    apply Classical.byContradiction
    intro ne
    apply no
    refine ⟨if K = A then u else v,?_⟩
    intro x mx y my k j d
    rcases h x mx y my (k.trans j.symm) d with ⟨a,e⟩|⟨b,e⟩|⟨_,a,_⟩
    · rw [if_pos (k.symm.trans a)];exact e
    · rw [if_neg (fun q => ne (q.symm.trans (k.symm.trans b)))];exact e
    exact (ne a).elim
  have s : onlyAt F A := by
    intro x mx y my k d
    rcases h x mx y my k d with ⟨a,_⟩|⟨b,_⟩|⟨a,_⟩
    · exact a
    · exact b.trans eq.symm
    exact a
  have e : K = A := by
    apply Classical.byContradiction
    intro ne
    exact no ⟨0,fun x mx y my k j d => (ne (k.symm.trans (s x mx y my (k.trans j.symm) d))).elim⟩
  rw [e]
  exact s

/-- A split into two pairs of rows requires both excess readings on
the same side of the split.  Even two distinct exceptional keys fail. -/
theorem pairSplitForces (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F) (md : d ∈ exits2 F)
    (nd : [val a,val b,val c,val d].Nodup)
    (ka : key a.1 = K) (kb : key b.1 = K) (kc : key c.1 = J) (kd : key d.1 = J)
    (ne : K ≠ J) (n : effective F = 2) :
    (onlyAt F K ∧ ¬∃ t, singleAt F K t) ∨ (onlyAt F J ∧ ¬∃ t, singleAt F J t) := by
  by_cases hK : ∃ t, singleAt F K t
  · have hJ : ¬∃ t, singleAt F J t := by
      obtain ⟨t,u⟩ := hK
      rintro ⟨s,v⟩
      exact noPairSplit p out num z ma mb mc md nd ka kb kc kd ne u v
    exact .inr ⟨twoRepeatOnlyAt n hJ,hJ⟩
  exact .inl ⟨twoRepeatOnlyAt n hK,hK⟩
end MC.Cut.Strip.Fold.Triad.Exterior
