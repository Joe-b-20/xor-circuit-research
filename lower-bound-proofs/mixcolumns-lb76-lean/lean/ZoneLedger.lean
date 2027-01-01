import Zone87
import Joint86
import Lower76
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
variable {R : Word}

def copies (F : List Gate) := ((ledger F outputs).map fun p => p.2.length-1).sum
def blanks (F : List Gate) := ((ledger F outputs).map fun p => 1-p.2.length).sum

theorem balance (F : List Gate) (R : Word) :
    F.length + ((ledger F R).map fun p => p.2.length-1).sum =
    (rebuild F R).length + ((ledger F R).map fun p => 1-p.2.length).sum := by
  induction F generalizing R with
  | nil => rfl
  | cons g F ih =>
    have h := ih (needs g F R)
    rw [ledger,rebuild,List.length_cons,List.length_append,List.length_map]
    simp only [List.map_cons,List.sum_cons];omega

def Entry (p : Gate × Word) :=
  p.2.Nodup ∧ ∀ x ∈ p.2, x ≠ 0 ∧ val p.1 &&& hull x = x ∧
    val (fragment p.1 x) = x ∧ (fragment p.1 x).1 ≠ 0 ∧ (fragment p.1 x).2 ≠ 0

theorem entries (w : wellFormed F) (n : R.Nodup) (s : Supported F R) :
    (ledger F R).map Prod.fst = F ∧ ∀ e ∈ ledger F R, Entry e := by
  induction F generalizing R with
  | nil => simp [ledger]
  | cons g F ih =>
    obtain ⟨h,v⟩ := ih (R:=needs g F R) (wf_cons.mp w).2 (distinct_nodup _) (supportedNext w s)
    rw [ledger,List.map_cons,h]
    refine ⟨rfl,?_⟩
    intro e m
    rcases List.mem_cons.mp m with rfl|l
    · refine ⟨n.filter _,?_⟩
      intro x a
      obtain ⟨y,z,_⟩ := neededHere s a
      exact ⟨(s _ (List.mem_filter.mp a).1).1,y,z,splitOperands w s a⟩
    exact v _ l

theorem copied (h : Computes F) (m : 0 < copies F) :
    ∃ g ∈ F, ∃ x y, (g.1 &&& hull x ≠ 0 ∧ g.2 &&& hull x ≠ 0 ∧ val g &&& hull x = x) ∧
      (g.1 &&& hull y ≠ 0 ∧ g.2 &&& hull y ≠ 0 ∧ val g &&& hull y = y) ∧
      hull x ≠ hull y ∧ x ≠ y ∧
      ∃ U, (g,U) ∈ ledger F outputs ∧ x ∈ U ∧ y ∈ U := by
  obtain ⟨l,b⟩ := entries h.1 (show outputs.Nodup by native_decide) (initialSupport h)
  have k : ∃ p ∈ ledger F outputs, 2 ≤ p.2.length := by
    apply Classical.byContradiction;intro no
    have z : copies F = 0 := zeros (by
      intro n u
      obtain ⟨p,t,rfl⟩ := List.mem_map.mp u
      have a : ¬2 ≤ p.2.length := fun v => no ⟨p,t,v⟩
      omega)
    omega
  obtain ⟨⟨g,U⟩,u,z⟩ := k
  have wg : g ∈ F := by rw [←l];exact List.mem_map_of_mem (f:=Prod.fst) u
  match U with
  | [] | [_] => simp at z
  | x::y::L =>
    obtain ⟨d,v⟩ := b _ u
    have t := v x List.mem_cons_self
    have a := v y (List.mem_cons_of_mem _ List.mem_cons_self)
    have r : x ≠ y := fun e => (List.nodup_cons.mp d).1 (by simp [e])
    have unequal : hull x ≠ hull y := fun e => r (t.2.1.symm.trans
      ((congrArg (fun j => val g &&& j) e).trans a.2.1))
    exact ⟨g,wg,x,y,⟨t.2.2.2.1,t.2.2.2.2,t.2.1⟩,⟨a.2.2.2.1,a.2.2.2.2,a.2.1⟩,
      unequal,r,_,u,List.mem_cons_self,List.mem_cons_of_mem _ List.mem_cons_self⟩

theorem unrestrictedLedger (h : Computes F) :
    Local (rebuild F outputs) ∧
    F.length + copies F = (rebuild F outputs).length + blanks F ∧
    87 + blanks F ≤ F.length + copies F ∧
    (F.length ≤ 76 → 11 + blanks F ≤ copies F) ∧
    (F.length ≤ 87 → (blanks F < copies F ∨
      (rebuild F outputs).length = 87 ∧ F.length = 87 ∧ blanks F = copies F)) := by
  have v := reconstruction h
  have b := local87 v
  have a : F.length + copies F = (rebuild F outputs).length + blanks F := balance F outputs
  exact ⟨v,a,by omega,by omega,by omega⟩

theorem witnessLedger :
    (rebuild witness outputs).length = 88 ∧ blanks witness = 0 ∧ copies witness = 0 ∧
    leftSide witness = 2 ∧ rightSide witness = 3 ∧
    witness.all (fun g => positions.all fun j => !(insideZone j (val g)) ||
      (insideZone j g.1 && insideZone j g.2)) := by native_decide

#print axioms MC.Cut.Strip.Zones.unrestrictedLedger
#print axioms MC.Cut.Strip.Zones.witnessLedger
end MC.Cut.Strip.Zones
