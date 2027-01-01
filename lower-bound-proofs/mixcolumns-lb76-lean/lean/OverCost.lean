import MergeState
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
open MC.Dual Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Seventh (highOnly)

/-- Discarding every earlier occurrence of a repeated projection
retains a representative of each key. -/
theorem repList (R : Word) :
    ∃ S : Word, R.map key ⊆ S ∧ S.length + excess R = R.length := by
  induction R with
  | nil => exact ⟨[],List.Subset.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨S,h,u⟩ := ih
    rw [List.map_cons,List.length_cons,excess]
    split
    · rename_i a
      exact ⟨S,List.cons_subset.mpr ⟨h a,h⟩,by omega⟩
    exact ⟨key x::S,List.cons_subset.mpr ⟨List.mem_cons_self,fun _ m =>
        List.mem_cons_of_mem _ (h m)⟩,by rw [List.length_cons];omega⟩

theorem countExcess {A : Word} (nd : A.Nodup) (incl : A ⊆ R.map key) :
    A.length + excess R ≤ R.length := by
  obtain ⟨S,h,u⟩ := repList R
  have := Sharing.length_le nd (fun _ m => h (incl m))
  omega

/-- Each repeated projected root is paid for in addition to a whole
fresh implementation of the visible projection. -/
theorem overWitness (ok : Computes F) :
    ∃ G, Valid G ∧ (G.filter Triple.helper).length ≤ (F.filter Triple.helper).length ∧
      over F + (G.filter charged).length ≤ (F.filter charged).length := by
  have run0 : containsAll (0 :: inputs) F :=
    Ripple.fromInputs ok.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,h,c,_,s⟩ := Core.assembleSub run0 (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (ok.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  obtain ⟨G,v,r,t⟩ := sub (show Valid H from ⟨h,c⟩)
  refine ⟨G,v,Nat.le_trans r (s.filter _).length_le,?_⟩
  let Y := inputs.filter (fun x => !Triple.quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append (t.trans (((s.filter charged).map val).map key)) (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  unfold over
  change ((G.filter charged).map val ++ Y).length + excess (base F) ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

theorem overCost (ok : Computes F) :
    over F + 31 ≤ (F.filter charged).length ∧
    ((F.filter Triple.helper).length ≤ 10 → over F + 33 ≤ (F.filter charged).length) := by
  obtain ⟨G,v,r,q⟩ := overWitness ok
  rw [split_charge] at q
  obtain ⟨a,b⟩ := baseCost v
  exact ⟨by omega,fun h => by have := b (by omega);omega⟩

theorem overVisible (ok : Computes F) :
    over F + (F.filter incoming).length + 31 ≤ visible F ∧
    ((F.filter Triple.helper).length ≤ 10 → over F + (F.filter incoming).length + 33 ≤ visible F) := by
  obtain ⟨a,b⟩ := overCost ok
  rw [split_charge] at a b
  have := Seventh.counts F
  unfold visible
  exact ⟨by omega,fun h => by have := b h;omega⟩

theorem overPrice (ok : Computes F) :
    over F + 45 + cost (captured F localRows).length ≤ visible F ∧
    over F + 45 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ visible F ∧
    ((F.filter Triple.helper).length ≤ 10 →
      over F + 47 + cost (captured F localRows).length ≤ visible F) := by
  obtain ⟨a,b⟩ := table ok
  obtain ⟨c,d⟩ := overVisible ok
  exact ⟨by omega,by omega,fun h => by have := d h;omega⟩
end MC.Cut.Strip.Fold.Triad.Exterior
