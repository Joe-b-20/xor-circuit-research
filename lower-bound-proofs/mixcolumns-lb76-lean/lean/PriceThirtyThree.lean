import ChargeShape
import Unique33
import DistinctMixed
import Fifty
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x : Mask}

open TwoGap (M lowKey)
open TwoGap.Shear (Conflict move)

def TwoLabels (F : List Gate) : Prop :=
  ∃ x ∈ wires F, nib 0 x ≠ 0 ∧ nib 3 x ≠ 0 ∧
      ∃ y ∈ wires F, nib 0 y ≠ 0 ∧ nib 3 y ≠ 0 ∧ lowKey x ≠ lowKey y

/-- The two genuinely different mixed pairs in the compact witness
must both have been present before projection. -/
theorem twoLabelsAt33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    TwoLabels F := by
  obtain ⟨_,G,p,_,n,_,h,t,_⟩ := ExactCharge.thirteen ok cap
  have back (x : Mask) (w : x ∈ wires G) (a : nib 0 x ≠ 0) (b : nib 3 x ≠ 0) :
      ∃ y ∈ wires F, nib 0 y = nib 0 x ∧ nib 3 y = nib 3 x := by
    obtain ⟨g,u,_,d,r⟩ := TwoGap.fullMixed p (.inl ⟨rfl,rfl⟩) w a b
    obtain ⟨m,q⟩ := List.mem_filter.mp u
    have c : charged g := by
      have k := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).1).1
      cases e : charged g
      · rw [charges g e] at k;contradiction
      rfl
    obtain ⟨y,j,e⟩ := List.mem_map.mp (t.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,c⟩)))
    obtain ⟨f,l,rfl⟩ := List.mem_map.mp j
    have k := TwoGap.Shear.keyNibs (val f)
    exact ⟨_,tailVal (List.mem_map_of_mem (List.mem_filter.mp l).1),
      k.1.symm.trans (by rw [e,d]),k.2.1.symm.trans (by rw [e,r])⟩
  obtain ⟨x,m,a,b,y,k,i,j,v⟩ := TwoGap.Shear.distinctMixed p (by omega) (by omega)
  obtain ⟨z,o,u,w⟩ := back x m a b
  obtain ⟨t,s,d,f⟩ := back y k i j
  exact ⟨z,o,by rwa [u],by rwa [w],t,s,by rwa [d],by rwa [f],by unfold lowKey;rw [u,w,d,f];exact v⟩

/-- For each of the eight odd nibbles there is just one unordered
conflicting pair of projected active values. -/
theorem eightUnique (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (u : Nib) (hu : TwoGap.Shear.parity u) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u ∧
      ∀ z w, Conflict F z w → nib 7 z ^^^ nib 7 w = u →
        (key x = key z ∧ key y = key w) ∨ (key x = key w ∧ key y = key z) := by
  obtain ⟨x,y,a,r⟩ := oddConflicts33 ok cap hu
  exact ⟨x,y,a,r,fun _ _ b t => uniqueConflict33 ok cap (twoLabelsAt33 ok cap) a b (r.trans t.symm)⟩

theorem tightShear (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    {e : Mask} (he : Triple.high e = e) (o : odd e) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length = 28 ∧ 2 ≤ (M G 0 3).length ∧
      ∀ x ∈ wires F, act x → move e (key x) ∈ wires G := by
  obtain ⟨G,p,n,m,w,_⟩ := saturated33 ok cap (twoLabelsAt33 ok cap) he o
  exact ⟨G,p,n,m,w⟩

theorem noPaid (p : Valid F) (cap : (F.filter charged).length ≤ 33 + over F) :
    Joint.paid F 7 = 0 := by
  apply Nat.eq_zero_of_not_pos;intro n
  obtain ⟨x,m,y,i,z,j,rfl,ne,a⟩ := Seventh.initialHigh p n
  have test : inputs.all (fun y => inputs.all (fun z => decide (y ≠ z →
      (y ^^^ z) &&& stripe 7 = y ^^^ z →
      ¬Triple.act (y ^^^ z) ∧ nib 7 (y ^^^ z) ≠ 0 ∧ TwoGap.Shear.odd (y ^^^ z) = false))) :=
    by native_decide
  obtain ⟨d,u,f⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp test _ i) _ j) ne a
  have := anyEven34 p.ok m d u f
  omega

theorem plan34 (ok : Computes F) (s : QuietRoutes.Plan88 F) :
    34 + over F ≤ (F.filter charged).length ∧ 51 ≤ visible F + (F.filter TwoHoles.aux2).length := by
  obtain ⟨P,rfl,t,e⟩ := s
  have p : Valid P.root := ⟨ok,t.fr⟩
  have n := (Bundle.Stage.paidFacts t (Nat.le_of_eq e)).2.2.2.2.2.1
  have b : 34 + over P.root ≤ (P.root.filter charged).length := by
    apply Nat.le_of_not_gt;intro l
    have := noPaid p (by omega)
    omega
  refine ⟨b,?_⟩
  apply Nat.le_of_not_gt;intro l
  have := (floorFifty ok (by omega)).charge
  omega

theorem twoBranches (ok : Computes F) (l : F.length ≤ 76) (c : Clean F [5,6]) :
    FloorFifty F ∧ 2 ∈ branchBlocks F ∧ 7 ∈ branchBlocks F ∧
      Joint.paid F 7 = 0 ∧ ¬QuietRoutes.Plan88 F := by
  have p := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  obtain ⟨r,_,a,_⟩ := quiet56At76 ok l c
  have k := r.charge
  exact ⟨r,a,branchAt33 p (by omega),noPaid p (by omega),
    fun s => by have := (plan34 ok s).1;omega⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior

