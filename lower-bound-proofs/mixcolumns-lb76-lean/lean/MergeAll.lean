import MergeTight
import AuxFour
import ResetAll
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
open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (ext)
noncomputable section

theorem retainAll (h : L.map Prod.snd = labels F) :
    (retain L).map Prod.snd = (F.filter allExt).map edge := by
  have a : (retain L).map Prod.snd = (L.map Prod.snd).filter (fun x => ext x != 0) := by
    unfold retain;rw [List.filter_map];rfl
  rw [a,h,labels,List.filter_map,List.filter_filter]
  have t : (fun g => ((fun x => ext x != 0) ∘ edge) g && incoming g) = allExt := by
    funext g;rw [Bool.and_comm];rfl
  rw [t]

theorem keepPrior (r : priorReads F L) : priorReads F (retain L) := by
  intro i mi x j b
  obtain ⟨a,k,h,u⟩ := r i mi x j b
  have t : (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD i :=
    List.all_eq_true.mp (by native_decide : axes8.all fun i =>
      (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD i) _ mi
  have n : ext a.2 ≠ 0 := by
    intro z
    have q := congrArg (fun x : Mask => x.getLsbD i) z
    simp [ext,h,t] at q
  exact ⟨a,List.mem_filter.mpr ⟨k,bne_iff_ne.mpr n⟩,h,u⟩

theorem expandAll (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = labels F) (e : early F L) (k : recorded L U) :
    ∃ T V, early F T ∧ T.map Prod.fst ⊆ V ++ U ∧
      (∀ i, TwoHoles.reads (atBit T i) = TwoHoles.reads (atBit (retain L) i)) ∧
      12 + (readMisses T (V ++ U)).length + (pastRows T).length + V.length ≤
        (F.filter allExt).length + (F.filter aux2).length ∧
      V.length ≤ (F.filter aux2).length ∧
      ((F.filter allExt).length = 12 → (F.filter aux2).length ≤ 1 → V.length = 0) := by
  have w : TwoHoles.available F (retain L) := by
    intro a m
    have y : a.2 ∈ labels F := by rw [←eq];exact List.mem_map_of_mem (List.mem_filter.mp m).1
    obtain ⟨s,u⟩ := labelQuiet p y
    exact ⟨u,.inl s⟩
  have sub : recorded (retain L) U := List.Subset.trans (List.Sublist.map Prod.fst
    (show (retain L).Sublist L from List.filter_sublist)).subset k
  obtain ⟨T,V,W,E,K,Q,Z,Y,H,N,R⟩ := expandAux p sp (List.Subset.refl F) p.ok.1 w
    (fun _ m => e _ (List.mem_filter.mp m).1) sub (keepPrior (rawPrior p out eq))
  have q := retainAll eq
  rw [q] at Y R
  have size := congrArg List.length q
  rw [List.length_map,List.length_map] at size
  have sl : (F.filter extEntry).Sublist (F.filter allExt) := by
    rw [←show (F.filter allExt).filter (fun g => ext (val g) != 0) = F.filter extEntry by
      rw [List.filter_filter];congr 1;funext g;exact Bool.and_comm _ _]
    exact List.filter_sublist
  have a := fourOutside p W (List.Subset.trans (sl.map edge).subset Y)
  have b := allAxes (pureIn W)
  have c := elems T
  have d := coveredReadLower (priorPure H) K
  refine ⟨T,V,E,K,sameReads Q,by omega,N,?_⟩
  intro num
  have n := twelve124 p (existsExit out)
  have le := sl.length_le
  rw [←List.Sublist.eq_of_length sl (by omega)] at R
  exact R (twelveND p (existsExit out) (by omega))

theorem allPrice (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ D : List (Nib × Mask), D.length = effective F ∧ (∀ a ∈ D, link (base F) a.2) ∧
      15 ≤ (F.filter allExt).length + (F.filter aux2).length + (changes D).length := by
  obtain ⟨L,D,U,q,e,j,r,w,_,u,k,_⟩ := compressedRead p out
  obtain ⟨T,V,y,_,b,z,_⟩ := expandAll p sp out q e k
  have := correctionCost (D:=D) y u V (fun i mi => (b i).trans ((retain_reads L i mi).trans (w i mi)))
  exact ⟨D,j,r,by omega⟩

theorem allRole (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (n : effective F = 1) (cap : (F.filter allExt).length + (F.filter aux2).length ≤ 13) :
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧
      Palette.Spare.permitted r (nib 2 x) (weight x 1) (weight x 2) ∧
      ((F.filter allExt).length + (F.filter aux2).length ≤ 12 → tightRole x r U) := by
  obtain ⟨L,D,U,q,e,j,b,w,_,u,k,m⟩ := compressedRead p out
  obtain ⟨T,V,y,t,i,z,f,d⟩ := expandAll p sp out q e k
  have lo := twelve124 p (existsExit out)
  have hh := allExtCount F
  have vz : V.length = 0 := by
    by_cases s : (F.filter allExt).length = 12
    · exact d s (by omega)
    omega
  rw [List.length_eq_zero_iff.mp vz,List.nil_append] at z t
  obtain ⟨⟨r,x⟩,rfl⟩ := List.length_eq_one_iff.mp (j.trans n)
  have a : r ∈ U := m List.mem_cons_self
  have eq : ∀ i ∈ axes8, TwoHoles.reads (atBit (retain L) i) =
      if x.getLsbD i then columnSig i ^^^ r else columnSig i :=
    fun i mi => (retain_reads L i mi).trans ((w i mi).trans (singleRead r x i))
  have o := oneExtraOf (F:=F) (U:=U) (L:=retain L) ⟨T,y,t,i,by omega⟩
  refine ⟨x,r,U,b _ List.mem_cons_self,a,u,Palette.Spare.oneDisplacement u a eq o,?_⟩
  intro tight
  apply tightOf u a eq
  intro j mj
  have h : directSig T j ∈ U := by
    apply Classical.byContradiction;intro no
    have bad : j ∈ readMisses T U := List.mem_filter.mpr ⟨mj,by simp [no]⟩
    have := List.length_pos_of_mem bad
    omega
  rwa [directSig,zeroContribution _ (by omega),zerosR,i] at h

end
end MC.Cut.Strip.Fold.Triad.Exterior
