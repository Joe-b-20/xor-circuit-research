import TripleConflict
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

def sixThrough (F : List Gate) (K : Mask) :=
  ∃ j ∈ axes 1, ∃ k ∈ axes 2, ∀ i ∈ axes8, i ≠ j → i ≠ k → entryBit F K i

private def matches3 (x y z : Mask) (p q r : Bool) (i : Nat) :=
  ((x.getLsbD i == p) && (y.getLsbD i == q) && (z.getLsbD i == r)) ||
  (!(x.getLsbD i) && !(y.getLsbD i) && !(z.getLsbD i))

private theorem tripleTest {w : Mask} (hx : x ∈ primary (col 2)) (hy : y ∈ primary (col 2))
    (hw : w ∈ primary (col 2)) (nd : [x,y,w].Nodup) (p q r : Bool) :
    ∃ j ∈ axes 1, ∃ k ∈ axes 2, ∀ i ∈ axes8, i ≠ j → i ≠ k → ¬matches3 x y w p q r i := by
  have tab : (primary (col 2)).all fun a => (primary (col 2)).all fun b =>
    (primary (col 2)).all fun c => decide ([a,b,c].Nodup → ∀ p q r : Bool,
      (axes 1).any fun j => (axes 2).any fun k =>
        axes8.all fun i => decide (i ≠ j → i ≠ k → ¬matches3 a b c p q r i)) :=
    by native_decide
  have h := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tab _ hx) _ hy) _ hw) nd p q r
  simpa only [List.any_eq_true,List.all_eq_true,decide_eq_true_eq] using h

/-- On each stripe the four column signatures, restricted to three
rows, are nonzero and distinct. A single possible root difference
can supply at most one of those four signatures. -/
theorem tripleSix (p : Valid F)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F)
    (nd : [val a,val b,val c].Nodup)
    (ka : key a.1 = K) (kb : key b.1 = K) (kc : key c.1 = K)
    (hK : singleAt F K t) : sixThrough F K := by
  have rowv {g : Gate} (m : g ∈ exits2 F) : val g ∈ primary (col 2) :=
    List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
  obtain ⟨r,hr⟩ := singleRow p ma ka hK
  obtain ⟨s,hs⟩ := singleRow p mb kb hK
  obtain ⟨v,hv⟩ := singleRow p mc kc hK
  obtain ⟨j,mj,k,mk,h⟩ := tripleTest (rowv ma) (rowv mb) (rowv mc) nd r s v
  refine ⟨j,mj,k,mk,?_⟩
  intro i m je ke
  by_cases e : (val a).getLsbD i = (r && t.getLsbD i)
  · by_cases f : (val b).getLsbD i = (s && t.getLsbD i)
    · apply hv i m
      intro g
      apply h i m je ke
      cases w : t.getLsbD i <;> simp [matches3,e,f,g,w]
    exact hs i m f
  exact hr i m e

/-- Three distinct exits at one key, with at most one nonzero displacement. -/
def threeAt (F : List Gate) (K : Mask) :=
  ∃ a ∈ exits2 F, ∃ b ∈ exits2 F, ∃ c ∈ exits2 F,
    [val a,val b,val c].Nodup ∧ key a.1 = K ∧ key b.1 = K ∧ key c.1 = K ∧
    ∃ t, singleAt F K t

private theorem pairOrTriple (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (ma : a ∈ exits2 F) (mb : b ∈ exits2 F) (mc : c ∈ exits2 F) (md : d ∈ exits2 F)
    (nd : [val a,val b,val c,val d].Nodup)
    (ne : K ≠ J) (hK : singleAt F K t) (hJ : singleAt F J u)
    (ka : key a.1 = K) (kb : key b.1 = K ∨ key b.1 = J)
    (kc : key c.1 = K ∨ key c.1 = J) (kd : key d.1 = K ∨ key d.1 = J) :
    ∃ K, threeAt F K := by
  have h := nd
  simp at h
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := h
  rcases kb with bK|bJ
  · rcases kc with cK|cJ
    · exact ⟨K,a,ma,b,mb,c,mc,by simp [ab,ac,bc],ka,bK,cK,_,hK⟩
    rcases kd with dK|dJ
    · exact ⟨K,a,ma,b,mb,d,md,by simp [ab,ad,bd],ka,bK,dK,_,hK⟩
    exact (noPairSplit p out num z ma mb mc md nd ka bK cJ dJ ne hK hJ).elim
  rcases kc with cK|cJ
  · rcases kd with dK|dJ
    · exact ⟨K,a,ma,c,mc,d,md,by simp [ac,ad,cd],ka,cK,dK,_,hK⟩
    exact (noPairSplit p out num z ma mc mb md (by simp [ab,ac,ad,Ne.symm bc,bd,cd])
      ka cK bJ dJ ne hK hJ).elim
  rcases kd with dK|dJ
  · exact (noPairSplit p out num z ma md mb mc (by simp [ab,ac,ad,bc,Ne.symm bd,Ne.symm cd])
      ka dK bJ cJ ne hK hJ).elim
  exact ⟨J,b,mb,c,mc,d,md,by simp [bc,bd,cd],bJ,cJ,dJ,_,hJ⟩

theorem twoGroups (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) :
    (∃ K, onlyAt F K ∧ ∀ g ∈ exits2 F, key g.1 = K) ∨
    (∃ a ∈ exits2 F, stableAt F (key a.1)) ∨ ∃ K, threeAt F K := by
  by_cases e : ∃ a ∈ exits2 F, stableAt F (key a.1)
  · exact .inr (.inl e)
  obtain ⟨K,J,t,u,h⟩ := twoRepeatProfile n
  have keys {g : Gate} (m : g ∈ exits2 F) : key g.1 = K ∨ key g.1 = J := by
    apply Classical.byContradiction
    intro no
    apply e
    refine ⟨g,m,?_⟩
    intro x mx y my a b
    apply Classical.byContradiction; intro r
    apply no
    rcases h x mx y my (a.trans b.symm) r with ⟨v,_⟩|⟨v,_⟩|⟨v,_⟩
    · exact .inl (a.symm.trans v)
    · exact .inr (a.symm.trans v)
    exact .inl (a.symm.trans v)
  by_cases ne : K = J
  · subst J
    refine .inl ⟨K,?_,fun _ m => (keys m).elim id id⟩
    intro x mx y my a b
    rcases h x mx y my a b with ⟨r,_⟩|⟨r,_⟩|⟨r,_⟩ <;> exact r
  have hK : singleAt F K t := by
    intro x mx y my a b r
    rcases h x mx y my (a.trans b.symm) r with ⟨_,v⟩|⟨v,_⟩|⟨_,v,_⟩
    · exact v
    · exact (ne (a.symm.trans v)).elim
    exact (ne v).elim
  have hJ : singleAt F J u := by
    intro x mx y my a b r
    rcases h x mx y my (a.trans b.symm) r with ⟨v,_⟩|⟨_,v⟩|⟨_,v,_⟩
    · exact (ne (v.symm.trans a)).elim
    · exact v
    exact (ne v).elim
  obtain ⟨a,ma,_⟩ := List.mem_map.mp (out (show row 2 ∈ _ by decide))
  obtain ⟨b,mb,c,mc,d,md,nd⟩ := completeRows out ma
  right;right
  rcases keys ma with k|j
  · exact pairOrTriple p out num z ma mb mc md nd ne hK hJ k (keys mb) (keys mc) (keys md)
  exact pairOrTriple p out num z ma mb mc md nd (Ne.symm ne) hJ hK j
    (keys mb).symm (keys mc).symm (keys md).symm

/-- With two excess roots, either both exceptions and all exits are
confined to a single key, or at least three coordinates of each stripe
enter through the same key. All keys here are actual circuit projections. -/
theorem twoConcentration (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 2) :
    (∃ K, onlyAt F K ∧ ∀ g ∈ exits2 F, key g.1 = K) ∨ ∃ K, sixThrough F K := by
  rcases twoGroups p out num z n with o|⟨a,ma,h⟩|⟨K,a,ma,b,mb,c,mc,nd,ka,kb,kc,t,hK⟩
  · exact .inl o
  · obtain ⟨j,mj,f⟩ := stableSeven p out num z n ma h
    exact .inr ⟨key a.1,j,mj,2,List.mem_cons_self,fun i m t _ => f i m t⟩
  exact .inr ⟨K,tripleSix p ma mb mc nd ka kb kc hK⟩
end MC.Cut.Strip.Fold.Triad.Exterior
