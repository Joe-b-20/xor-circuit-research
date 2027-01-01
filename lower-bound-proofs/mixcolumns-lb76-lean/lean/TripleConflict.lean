import PairedConflict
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
variable {a b c d : Gate} {K J u v : Mask}

theorem twoRootSpan (n : effective F = 2) :
    ∃ u v : Mask, ∀ x, link (base F) x →
      x &&& in12 = 0 ∨ x &&& in12 = u ∨ x &&& in12 = v ∨ x &&& in12 = u ^^^ v := by
  obtain ⟨_,_,u,v,h⟩ := twoRepeatProfile n
  refine ⟨u,v,?_⟩
  rintro _ ⟨x,mx,y,my,k,rfl⟩
  by_cases z : (x ^^^ y) &&& in12 = 0
  · exact .inl z
  rcases h x mx y my k z with ⟨_,e⟩|⟨_,e⟩|⟨_,_,e⟩
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr e))

private theorem rankTwo {w : Mask}
    (p : x = 0 ∨ x = u ∨ x = v ∨ x = u ^^^ v)
    (q : y = 0 ∨ y = u ∨ y = v ∨ y = u ^^^ v)
    (r : w = 0 ∨ w = u ∨ w = v ∨ w = u ^^^ v) :
    0 ∈ [x,y,w,x ^^^ y,x ^^^ w,y ^^^ w,x ^^^ y ^^^ w] := by
  by_cases a : x = 0
  · simp [a]
  by_cases b : y = 0
  · simp [b]
  by_cases c : w = 0
  · simp [c]
  rcases p.resolve_left a with p|p|p <;> rcases q.resolve_left b with q|q|q <;>
    rcases r.resolve_left c with r|r|r <;> rw [p,q,r] <;> simp <;> bv_decide

private theorem spanTest {A B C D : Mask}
    (ma : A ∈ primary (col 2)) (mb : B ∈ primary (col 2))
    (mc : C ∈ primary (col 2)) (md : D ∈ primary (col 2))
    (nd : [A,B,C,D].Nodup) :
    ∀ y ∈ [B,C,D,B ^^^ C,B ^^^ D,C ^^^ D,B ^^^ C ^^^ D],
      ∃ i ∈ axes8, A.getLsbD i ∧ y.getLsbD i := by
  have t : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
      (primary (col 2)).all fun c => (primary (col 2)).all fun d =>
        decide ([a,b,c,d].Nodup →
          [b,c,d,b ^^^ c,b ^^^ d,c ^^^ d,b ^^^ c ^^^ d].all fun x =>
            axes8.any fun i => a.getLsbD i && x.getLsbD i) := by native_decide
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp t _ ma) _ mb) _ mc) _ md) nd
  simpa only [List.all_eq_true,List.any_eq_true,Bool.and_eq_true_iff] using h

private def agreeOn (A B C : Mask) :=
  ∀ i ∈ axes8, A.getLsbD i → B.getLsbD i = C.getLsbD i

private theorem agreeXor {A B C D E : Mask} (p : agreeOn A B C) (q : agreeOn A D E) :
    agreeOn A (B ^^^ D) (C ^^^ E) := by
  intro i m h
  simp only [BitVec.getLsbD_xor,p i m h,q i m h]

private theorem rowAt {a : Gate} (m : a ∈ exits2 F) : val a ∈ primary (col 2) :=
  List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1

/-- All coordinates of an exit enter at its key if no pair of roots
at that key can disagree on those coordinates. -/
theorem allAtStable (p : Valid F) (ma : a ∈ exits2 F)
    (stable : ∀ x ∈ base F, ∀ y ∈ base F, key x = key a.1 → key y = key a.1 →
      (x ^^^ y) &&& in12 = 0) : ∀ i ∈ axes8, (val a).getLsbD i → entryBit F (key a.1) i := by
  obtain ⟨x,mx,y,my,k,j,h⟩ := keyExit p ma
  intro i mi r
  apply h
  have e := congrArg (fun x : Mask => x.getLsbD i) (stable x mx y my k j)
  simp only [bitOn12 mi] at e
  simp [e,r]

theorem stableOnlyAt (o : onlyAt F K) (j : J ≠ K) :
    ∀ x ∈ base F, ∀ y ∈ base F, key x = J → key y = J →
      (x ^^^ y) &&& in12 = 0 := by
  intro x mx y my k l
  apply Classical.byContradiction; intro n
  exact j (k.symm.trans (o x mx y my (k.trans l.symm) n))

/-- An exit that gets every coordinate from entries cannot be the only
exit on its key. Otherwise the other three rows have rank at most two
on this row's support, whereas the AES matrix gives rank three. -/
theorem noSoloStable (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F) (md : d ∈ exits2 F)
    (nd : [val a,val b,val c,val d].Nodup) (n : effective F = 2)
    (entered : ∀ i ∈ axes8, (val a).getLsbD i → entryBit F (key a.1) i) :
    key b.1 = key a.1 ∨ key c.1 = key a.1 ∨ key d.1 = key a.1 := by
  apply Classical.byContradiction
  intro no
  have force {g : Gate} (m : g ∈ exits2 F) (ne : key g.1 ≠ key a.1) :
      ∃ x, link (base F) x ∧ agreeOn (val a) (val g) (x &&& in12) := by
    obtain ⟨x,mx,y,my,k,j,h⟩ := keyExit p m
    refine ⟨x ^^^ y,⟨x,mx,y,my,k.trans j.symm,rfl⟩,?_⟩
    intro i mi r
    rw [bitOn12 mi]
    apply Classical.byContradiction
    exact fun t => ne (separate (uniqueInput p out num z) mi (h _ t) (entered _ mi r))
  obtain ⟨x,lx,hx⟩ := force mb (fun t => no (.inl t))
  obtain ⟨y,ly,hy⟩ := force mc (fun t => no (.inr (.inl t)))
  obtain ⟨w,lw,hw⟩ := force md (fun t => no (.inr (.inr t)))
  obtain ⟨u,v,h⟩ := twoRootSpan n
  have bad {B : Mask} (m : B ∈ [val b,val c,val d,val b ^^^ val c,val b ^^^ val d,
      val c ^^^ val d,val b ^^^ val c ^^^ val d]) {x : Mask} (e : agreeOn (val a) B x)
      (f : (0 : Mask) = x) : False := by
    obtain ⟨i,mi,r,s⟩ := spanTest (rowAt ma) (rowAt mb) (rowAt mc) (rowAt md) nd B m
    have diff := e i mi r
    simp [s,← f] at diff
  have r := rankTwo (h x lx) (h y ly) (h w lw)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with f|f|f|f|f|f|f
  · exact bad (by simp) hx f
  · exact bad (by simp) hy f
  · exact bad (by simp) hw f
  · exact bad (by simp) (agreeXor hx hy) f
  · exact bad (by simp) (agreeXor hx hw) f
  · exact bad (by simp) (agreeXor hy hw) f
  exact bad (by simp) (agreeXor (agreeXor hx hy) hw) f

private theorem pairCover {x y : Mask} (mx : x ∈ primary (col 2))
    (my : y ∈ primary (col 2)) (ne : x ≠ y) :
    ∃ j ∈ axes 1, ∀ i ∈ axes8, i ≠ j → x.getLsbD i ∨ y.getLsbD i := by
  have t : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
    decide (a ≠ b → (axes 1).any fun j => axes8.all fun i =>
      (i == j) || a.getLsbD i || b.getLsbD i) := by native_decide
  obtain ⟨j,m,h⟩ := List.any_eq_true.mp
    (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t _ mx) _ my) ne)
  refine ⟨j,m,?_⟩
  intro i mi nj
  simpa [nj] using List.all_eq_true.mp h _ mi

/-- With two excess roots, any key without a root difference that
carries an exit must receive at least seven of the eight entry bits.
The possible missing coordinate is on stripe 1. -/
theorem stableSevenBits (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F) (md : d ∈ exits2 F)
    (nd : [val a,val b,val c,val d].Nodup) (n : effective F = 2)
    (stable : ∀ x ∈ base F, ∀ y ∈ base F, key x = key a.1 → key y = key a.1 →
      (x ^^^ y) &&& in12 = 0) :
    ∃ j ∈ axes 1, ∀ i ∈ axes8, i ≠ j → entryBit F (key a.1) i := by
  have e := allAtStable p ma stable
  have f {g : Gate} (m : g ∈ exits2 F) (ne : val a ≠ val g) (k : key g.1 = key a.1) :
      ∃ j ∈ axes 1, ∀ i ∈ axes8, i ≠ j → entryBit F (key a.1) i := by
    obtain ⟨j,mj,h⟩ := pairCover (rowAt ma) (rowAt m) ne
    refine ⟨j,mj,?_⟩
    intro i mi nj
    rcases h i mi nj with r|s
    · exact e _ mi r
    rw [← k] at stable ⊢
    exact allAtStable p m stable i mi s
  have t := noSoloStable p out num z ma mb mc md nd n e
  simp at nd
  rcases t with r|r|r
  · exact f mb nd.1.1 r
  · exact f mc nd.1.2.1 r
  exact f md nd.1.2.2 r

theorem completeRows (out : primary (col 2) ⊆ (exits2 F).map val)
    (ma : a ∈ exits2 F) :
    ∃ b ∈ exits2 F, ∃ c ∈ exits2 F, ∃ d ∈ exits2 F, [val a,val b,val c,val d].Nodup := by
  have tab : (primary (col 2)).all fun x => (primary (col 2)).any fun y =>
    (primary (col 2)).any fun w => (primary (col 2)).any fun v =>
      decide ([x,y,w,v].Nodup) := by native_decide
  have h := List.all_eq_true.mp tab _ (rowAt ma)
  simp only [List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨x,mx,y,my,w,mw,nd⟩ := h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (out mx)
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (out my)
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (out mw)
  exact ⟨b,hb,c,hc,d,hd,nd⟩

def stableAt (F : List Gate) (K : Mask) :=
  ∀ x ∈ base F, ∀ y ∈ base F, key x = K → key y = K → (x ^^^ y) &&& in12 = 0

theorem stableSeven (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) (ma : a ∈ exits2 F) (stable : stableAt F (key a.1)) :
    ∃ j ∈ axes 1, ∀ i ∈ axes8, i ≠ j → entryBit F (key a.1) i := by
  obtain ⟨b,mb,c,mc,d,md,nd⟩ := completeRows out ma
  exact stableSevenBits p out num z ma mb mc md nd n stable
end MC.Cut.Strip.Fold.Triad.Exterior
