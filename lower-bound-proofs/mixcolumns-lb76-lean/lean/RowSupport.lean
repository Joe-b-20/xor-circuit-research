import KeyRead
import OneRepeat
import ThreeDisagree
import DirectInputs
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
open Core.Trim TwoHoles
variable {K d J : Mask} {i : Nat} {a b c : Gate}

/-- Entries on distinct keys have disjoint incidence on stripes 1 and 2. -/
theorem separate (u8 : direct F)
    (mi : i ∈ axes8) (m : entryBit F K i) (n : entryBit F J i) : K = J := by
  obtain ⟨u,h,_,_,one⟩ := u8 i mi
  obtain ⟨v,t,rfl,e⟩ := m
  obtain ⟨w,r,rfl,f⟩ := n
  rw [one v t e,one w r f]

theorem bitOn12 (mi : i ∈ axes8) (x : Mask) :
    (x &&& in12).getLsbD i = x.getLsbD i := by
  have h : axes8.all in12.getLsbD := by native_decide
  simp only [BitVec.getLsbD_and,List.all_eq_true.mp h i mi,Bool.and_true]

theorem someOn12 (h : x &&& in12 ≠ 0) : ∃ i ∈ axes8, x.getLsbD i := by
  apply Classical.byContradiction
  intro j
  apply h
  have k : ∀ i ∈ axes8, x.getLsbD i = false := by
    simpa only [not_exists,not_and,Bool.not_eq_true] using j
  simp [axes8,axes] at k
  unfold in12 stripe
  bv_decide

private theorem inRow (m : g ∈ exits2 F) : val g ∈ primary (col 2) :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1

private theorem commonBit (u : x ∈ primary (col 2)) (v : y ∈ primary (col 2)) :
    ∃ i ∈ axes8, x.getLsbD i ∧ y.getLsbD i := by
  have t : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
      axes8.any fun j => a.getLsbD j && b.getLsbD j := by native_decide
  simpa only [List.any_eq_true,Bool.and_eq_true_iff] using
    List.all_eq_true.mp (List.all_eq_true.mp t _ u) _ v

/-- Restricting all four rows to the support of any one of them still
separates all four. Only positions on stripes 1 and 2 are used. -/
private theorem distinctOn (t : K ∈ primary (col 2)) (u : x ∈ primary (col 2))
    (v : y ∈ primary (col 2))
    (same : ∀ i ∈ axes8, K.getLsbD i → x.getLsbD i = y.getLsbD i) : x = y := by
  have tab : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
      (primary (col 2)).all fun c => b == c || axes8.any fun j =>
        a.getLsbD j && (b.getLsbD j != c.getLsbD j) := by native_decide
  have w := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp tab _ t) _ u) _ v
  rcases Bool.or_eq_true_iff.mp w with r|r
  · exact eq_of_beq r
  obtain ⟨j,m,a⟩ := List.any_eq_true.mp r
  obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp a
  simp [same j m e] at h

def confined (F : List Gate) (K d : Mask) :=
  ∀ x ∈ base F, ∀ y ∈ base F, key x = key y → (x ^^^ y) &&& in12 ≠ 0 →
      key x = K ∧ (x ^^^ y) &&& in12 = d

theorem offKey (p : Valid F) (f : confined F K d)
    (m : g ∈ exits2 F) (j : key g.1 ≠ K) (mi : i ∈ axes8)
    (hit : (val g).getLsbD i) : entryBit F (key g.1) i := by
  obtain ⟨x,mx,y,my,e,r,t⟩ := keyExit p m
  have z : (x ^^^ y) &&& in12 = 0 := by
    apply Classical.byContradiction; intro n
    exact j (e.symm.trans (f _ mx _ my (e.trans r.symm) n).1)
  apply t
  have w := congrArg (fun a : Mask => a.getLsbD i) z
  simp only [bitOn12 mi] at w
  simp [w,hit]

/-- If one row exits away from K, every other exit at K must match d
throughout that row's support. -/
theorem forcedOn (p : Valid F) (_out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (f : confined F K d) (m : g ∈ exits2 F) (j : key g.1 ≠ K)
    (ma : a ∈ exits2 F) (ka : key a.1 = K) :
    ∀ i ∈ axes8, (val g).getLsbD i → (val a).getLsbD i = d.getLsbD i := by
  obtain ⟨x,mx,y,my,e,r,t⟩ := keyExit p ma
  have w (i : Nat) (mi : i ∈ axes8) (h : (val g).getLsbD i) :
      (val a).getLsbD i = ((x ^^^ y) &&& in12).getLsbD i := by
    rw [bitOn12 mi]
    apply Classical.byContradiction; intro n
    exact j ((separate u8 mi (offKey p f m j mi h) (t i n)).trans ka)
  have n : (x ^^^ y) &&& in12 ≠ 0 := by
    obtain ⟨i,mi,h,u⟩ := commonBit (inRow m) (inRow ma)
    intro en
    have q := w i mi h
    simp [en,u] at q
  rw [←(f _ mx _ my (e.trans r.symm) n).2]
  exact w

private theorem impossibleFour {a b c g : Gate} (H : Gate → Prop)
    (many : ∀ u ∈ [a,b,c,g], ∀ v ∈ [a,b,c,g], ∀ w ∈ [a,b,c,g],
        val u ≠ val v → val u ≠ val w → val v ≠ val w → ¬H u → ¬H v → ¬H w → False)
    (few : ∀ u ∈ [a,b,c,g], ∀ v ∈ [a,b,c,g], H u → H v → val u = val v)
    (ab : val a ≠ val b) (ac : val a ≠ val c) (ag : val a ≠ val g)
    (bc : val b ≠ val c) (bg : val b ≠ val g) (cg : val c ≠ val g) : False := by
  have ma : a ∈ [a,b,c,g] := by simp
  have mb : b ∈ [a,b,c,g] := by simp
  have mc : c ∈ [a,b,c,g] := by simp
  have mg : g ∈ [a,b,c,g] := by simp
  by_cases i : H a
  · exact many _ mb _ mc _ mg bc bg cg (fun h => ab (few _ ma _ mb i h))
      (fun h => ac (few _ ma _ mc i h)) (fun h => ag (few _ ma _ mg i h))
  by_cases j : H b
  · exact many _ ma _ mc _ mg ac ag cg i
      (fun h => bc (few _ mb _ mc j h)) (fun h => bg (few _ mb _ mg j h))
  by_cases t : H c
  · exact many _ ma _ mb _ mg ab ag bg i j (fun h => cg (few _ mc _ mg t h))
  exact many _ ma _ mb _ mc ab ac bc i j t

theorem oneKey (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (u8 : direct F)
    (f : confined F K d) (m : g ∈ exits2 F) : key g.1 = K := by
  apply Classical.byContradiction; intro j
  have few (a : Gate) (ma : a ∈ exits2 F) (b : Gate) (mb : b ∈ exits2 F)
      (ha : key a.1 = K) (hb : key b.1 = K) : val a = val b := by
    apply distinctOn (inRow m) (inRow ma) (inRow mb)
    intro i mi h
    exact (forcedOn p out u8 f m j ma ha i mi h).trans
      (forcedOn p out u8 f m j mb hb i mi h).symm
  obtain ⟨a,ma,ea⟩ := List.mem_map.mp (out (show row 2 ∈ _ by decide))
  obtain ⟨b,mb,eb⟩ := List.mem_map.mp (out (show row 10 ∈ _ by decide))
  obtain ⟨c,mc,ec⟩ := List.mem_map.mp (out (show row 18 ∈ _ by decide))
  obtain ⟨q,mq,eq⟩ := List.mem_map.mp (out (show row 26 ∈ _ by decide))
  have sub : [a,b,c,q] ⊆ exits2 F := by simp [List.cons_subset,ma,mb,mc,mq]
  refine impossibleFour (a:=a) (b:=b) (c:=c) (g:=q) (fun u => key u.1 = K) ?_
    (fun _ m _ n => few _ (sub m) _ (sub n)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro u mu v mv w mw uv uw vw hu hv hw
    apply threeDisagreeIf p (fun _ e i mi => directRead p u8 e i (List.mem_append.mpr (.inr mi))) (sub mu) (sub mv) (sub mw) uv uw vw
    intro t mt x mx y my e r
    apply Classical.byContradiction; intro n
    have tK := e.symm.trans (f _ mx _ my (e.trans r.symm) n).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl|rfl|rfl
    · exact hu tK
    · exact hv tK
    exact hw tK
  all_goals simp only [ea,eb,ec,eq]; decide
end MC.Cut.Strip.Fold.Triad.Exterior
