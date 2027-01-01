import MergePrice
import ReadDisplacement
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
noncomputable section

def weight (x : Mask) (j : Nat) := ((axes j).filter x.getLsbD).length

/-- In the zero-slack case the displacement joins opposite requests or
all four. Moreover, no other mask of those three types occurs anywhere
in the same merge history. -/
def tightRole (x : Mask) (r : Nib) (U : List Nib) :=
  (r = 5 ∨ r = 10 ∨ r = 15) ∧
    (∀ k ∈ U, k = 5 ∨ k = 10 ∨ k = 15 → k = r) ∧
    Palette.allowed r (weight x 1) (weight x 2)

theorem tightOf (p : Reach [] U) (h : k ∈ U)
    (eq : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) =
      if x.getLsbD i then columnSig i ^^^ k else columnSig i)
    (ok : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) ∈ U) : tightRole x k U := by
  have v : ∀ i ∈ axes8, (if x.getLsbD i then columnSig i ^^^ k else columnSig i) ∈ U := by
    intro i m;rw [←eq i m];exact ok _ m
  obtain ⟨a,b⟩ := signatureCases p h v
  exact ⟨a,b,weightConstraints p h x v⟩

theorem resetRole (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (n : resets F = 1) (cap : (F.filter extEntry).length + (F.filter aux2).length ≤ 13) :
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (resetRoots F) x ∧ r ∈ U ∧ Reach [] U ∧
      Palette.Spare.permitted r (nib 2 x) (weight x 1) (weight x 2) ∧
      ((F.filter extEntry).length + (F.filter aux2).length ≤ 12 → tightRole x r U) := by
  obtain ⟨L,D,U,q,e,j,b,w,_,u,k,m⟩ := resetRead p out
  obtain ⟨T,V,y,t,i,z,f,d⟩ := expandReset p sp out q e k
  have lo := twelve124 p (existsExit out)
  have vz : V.length = 0 := by
    by_cases s : (F.filter extEntry).length = 12
    · exact d s (by omega)
    omega
  rw [List.length_eq_zero_iff.mp vz,List.nil_append] at z t
  obtain ⟨⟨r,x⟩,rfl⟩ := List.length_eq_one_iff.mp (j.trans n)
  have a : r ∈ U := m List.mem_cons_self
  have eq : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) =
      if x.getLsbD i then columnSig i ^^^ r else columnSig i :=
    fun i mi => (w i mi).trans (singleRead r x i)
  have o := oneExtraOf (F:=F) (U:=U) (L:=L) ⟨T,y,t,i,by omega⟩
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

theorem originalRole (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (n : effective F = 1) (cap : (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧
      Palette.Spare.permitted r (nib 2 x) (weight x 1) (weight x 2) ∧
      ((F.filter incoming).length + (F.filter aux2).length ≤ 15 → tightRole x r U) := by
  obtain ⟨L,D,U,q,e,j,b,w,_,u,k,m⟩ := compressedRead p out
  obtain ⟨⟨r,x⟩,rfl⟩ := List.length_eq_one_iff.mp (j.trans n)
  have a : r ∈ U := m List.mem_cons_self
  have eq : ∀ i ∈ axes8, TwoHoles.reads (atBit L i) =
      if x.getLsbD i then columnSig i ^^^ r else columnSig i :=
    fun i mi => (w i mi).trans (singleRead r x i)
  have o := oneExtraRead p sp out q e k cap
  refine ⟨x,r,U,b _ List.mem_cons_self,a,u,Palette.Spare.oneDisplacement u a eq o,?_⟩
  intro tight
  obtain ⟨g,m,_⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  have lo := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  exact tightOf u a eq (fun i mi => k (exactReadsMem p out (by omega) (by omega) q i mi))

theorem singleStrong (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : over F = 1) :
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧
      tightRole x r U := by
  obtain ⟨V,r,x,q,v,h,m⟩ := singleLink p out num z n
  obtain ⟨a,b⟩ := signatureCases v h m
  exact ⟨x,r,V,q,h,v,a,b,weightConstraints v h x m⟩
end
end MC.Cut.Strip.Fold.Triad.Exterior
