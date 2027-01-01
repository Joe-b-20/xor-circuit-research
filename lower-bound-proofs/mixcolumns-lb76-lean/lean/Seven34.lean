import CleanNext
import ThreeProfiles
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
open Triple (act)
open MC.Dual Physical TwoHoles Core.Trim
variable {G : List Gate}

/-- Count disjoint active and inactive key lists against the total number
    of distinct root keys. Four inactive input keys are included in A
    whenever the caller wants to count only newly computed keys. -/
private theorem room36 (V : Word) (n : V.Nodup) (v : 36 ≤ V.length)
    (s : V ⊆ (base F).map key) (a : ∀ x ∈ V, act x) (A : List Mask) (nd : A.Nodup)
    (j : A ⊆ (base F).map key) (na : ∀ y ∈ A, ¬act y) :
    A.length + over F + 24 ≤ (F.filter charged).length := by
  have d : (V ++ A).Nodup := by
    refine List.nodup_append.mpr ⟨n,nd,?_⟩
    intro x m y t e
    exact na y t (e ▸ a _ m)
  have sub : V ++ A ⊆ (base F).map key := by
    intro x m
    exact (List.mem_append.mp m).elim (fun u => s u) (fun u => j u)
  have z := countExcess d sub
  rw [List.length_append] at z
  change V.length + A.length + over F ≤
    ((F.filter charged).map val ++ inputs.filter (fun x => !quiet x)).length at z
  rw [List.length_append,List.length_map,
      show (inputs.filter (fun x => !quiet x)).length = 12 by native_decide] at z
  omega

private theorem projectBill (v : Valid G)
    (s : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    over F + (G.filter charged).length ≤ (F.filter charged).length := by
  let Y := inputs.filter (fun y => !Triple.quiet y)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append s (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  unfold over
  change ((G.filter charged).map val ++ Y).length + excess (base F) ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega


theorem inactive33 (p : Valid F) (A : Word) (len : 9 ≤ A.length) (t : A.Nodup)
    (subA : A ⊆ (base F).map key) (d : ∀ y ∈ A, ¬Triple.act y) :
    33 + over F ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨G,q,_,s⟩ := sub p
  have := projectBill q s
  have := live28 q (by omega)
  obtain ⟨V,n,h,a,l,j⟩ := witnessLow q s
  have := room36 V n (by omega) h a A t subA d
  omega

theorem inactive34 (p : Valid F) (A : Word) (len : 10 ≤ A.length) (t : A.Nodup)
    (subA : A ⊆ (base F).map key) (d : ∀ y ∈ A, ¬Triple.act y) :
    34 + over F ≤ (F.filter charged).length := by
  apply Nat.le_of_not_gt
  intro low
  obtain ⟨G,q,_,s⟩ := sub p
  have := projectBill q s
  have := live28 q (by omega)
  obtain ⟨V,n,h,a,l,j⟩ := witnessLow q s
  have := room36 V n (by omega) h a A t subA d
  omega

/-- A clean seventh stripe supplies ten distinct inactive keys.
    A charge of at most 33 after projection forces 36 active keys. -/
theorem cleanSeven34 (p : Valid F) (cl : Clean F [7]) :
    34 + over F ≤ (F.filter charged).length := by
  obtain ⟨a,ma,b,mb,i,j,x,y,u,v,w⟩ := highPair (F:=F) (highTrace p cl)
  obtain ⟨A,len,t,subA,d⟩ := tenHigh p ma mb i j x y u v w
  exact inactive34 p A (by omega) t subA d

end MC.Cut.Strip.Fold.Triad.Exterior
