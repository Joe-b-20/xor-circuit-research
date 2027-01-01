import VisibleJoint
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
open Palette TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate}

private theorem freshInside (ok : Computes F) : ∃ G, Valid G ∧ G.Sublist F := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,h,c,_,s⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  exact ⟨G,⟨h,c⟩,s⟩

private theorem rootsInside (s : G.Sublist F) : base G ⊆ base F :=
  (show (base G).Sublist (base F) from
    List.Sublist.append ((s.filter charged).map val) (List.Sublist.refl _)).subset

/-- The original list's representatives also cover every root of its fresh sublist. -/
theorem realInside (p : Valid G) (s : G.Sublist F) (sp : quietAux G)
    (t : (G.filter incoming).length + (G.filter aux2).length ≤ 17) : 1 ≤ effective F := by
  have out := quietExitsAux p sp (smallAux p t)
  have cov : represents (base G) (collapse (base F)) :=
    fun x m => coverage x (rootsInside s m)
  obtain ⟨L,D,U,q,e,j,_,w,_,u,k,_⟩ := representativeRead p out cov
  obtain ⟨T,V,y,_,b,z,_⟩ := expandedReads p sp out q e k
  have price := correctionCost (D:=D) y u V (fun i mi => (b i).trans (w i mi))
  change D.length = effective F at j
  apply Nat.le_of_not_gt;intro zero
  rw [List.length_eq_zero_iff.mp (show D.length = 0 by omega),noChanges,List.length_nil] at price
  omega

theorem jointEffective (ok : Computes F) :
    16 ≤ effective F + (F.filter incoming).length + (F.filter aux2).length := by
  obtain ⟨G,p,s⟩ := freshInside ok
  have := (s.filter incoming).length_le
  have := (s.filter aux2).length_le
  apply Nat.le_of_not_gt;intro low
  have := smallAux p (by omega)
  have := fourAux p
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 G).length by omega)
  have := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  have sp : quietAux G := by intro u k;have := List.length_pos_of_mem k;omega
  have := realInside p s sp (by omega)
  omega

def equalityCases (F : List Gate) :=
  (over F = 0 ∧ (F.filter aux2).length = 1 ∧
    ∃ g ∈ F.filter aux2, key g.1 = key g.2 ∧ key g.1 ≠ 0) ∨
  (over F = 1 ∧ (F.filter aux2).length = 0 ∧ primary (col 2) ⊆ (exits2 F).map val ∧
    ∃ (x : Mask) (r : Nib) (U : List Nib), link (base F) x ∧ r ∈ U ∧ Reach [] U ∧
      tightRole x r U)

theorem jointEquality (ok : Computes F)
    (h : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    (F.filter incoming).length = 15 ∧ effective F = over F ∧
    over F + (F.filter aux2).length = 1 ∧ equalityCases F := by
  obtain ⟨G,p,s⟩ := freshInside ok
  have inc := (s.filter incoming).length_le
  have aux := (s.filter aux2).length_le
  have ov := overSublist s
  have j := jointOver p.ok
  have je := jointEffective ok
  have c := (compareRepeats F).1
  have cap := smallAux p (by omega)
  have := fourAux p
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 G).length by omega)
  have lo := fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  by_cases sp : quietAux G
  · have pos := realInside p s sp (by omega)
    have out := quietExitsAux p sp cap
    obtain ⟨x,r,U,⟨a,ma,b,mb,k,w⟩,e,u,d⟩ := singleStrong p out (by omega) (by omega) (by omega)
    have sub : exits2 G ⊆ exits2 F := (s.filter _).subset
    have rows : primary (col 2) ⊆ (exits2 F).map val := by
      intro y t
      obtain ⟨g,m,rfl⟩ := List.mem_map.mp (out t)
      exact List.mem_map_of_mem (sub m)
    exact ⟨by omega,by omega,by omega,.inr ⟨by omega,by omega,rows,x,r,U,
      ⟨a,rootsInside s ma,b,rootsInside s mb,k,w⟩,e,u,d⟩⟩
  have ne : ∃ g ∈ G.filter aux2, key g.1 = key g.2 ∧ key g.1 ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply sp
    intro u mu
    have b := (List.mem_filter.mp mu).2
    have q := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1
    rw [keyZero,val,keyAdd] at q
    have e : key u.1 = key u.2 := by bv_decide
    have z : key u.1 = 0 := Classical.byContradiction (fun nz => no ⟨u,mu,e,nz⟩)
    rw [keyZero,keyZero,←e]
    exact ⟨z,z⟩
  obtain ⟨u,mu,t⟩ := ne
  have := List.length_pos_of_mem mu
  exact ⟨by omega,by omega,by omega,.inl ⟨by omega,by omega,u,(s.filter aux2).subset mu,t⟩⟩

theorem visibleEquality (ok : Computes F) (h : visible F + (F.filter aux2).length ≤ 47 ∨
    (F.filter Triple.helper).length ≤ 10 ∧ visible F + (F.filter aux2).length ≤ 49) :
    (F.filter incoming).length = 15 ∧ effective F = over F ∧
    over F + (F.filter aux2).length = 1 ∧ equalityCases F := by
  apply jointEquality ok
  obtain ⟨a,b⟩ := overVisible ok
  rcases h with t|⟨n,t⟩
  · omega
  have := b n
  omega
#print axioms jointEffective
#print axioms jointEquality
#print axioms visibleEquality
end
end MC.Cut.Strip.Fold.Triad.Exterior
