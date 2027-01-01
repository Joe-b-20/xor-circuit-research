import EvenMix
import EvenRise
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x : Mask}

open Triple (face)
open Seventh (highOnly)
open TwoGap
namespace ExactCharge
variable {g : Gate}
private def terminalKeys : Word :=
  (primary (col 0) ++ primary (col 1) ++ primary (col 3) ++ primary (col 4)).map key

private theorem terminalIncluded (t : Triple.terminal g) (x : Mask) (e : key x = val g) :
    val g ∈ terminalKeys := by
  let J (y : Mask) := (nib 0 y,nib 3 y,nib 7 y)
  have tab : MC.Side.targets.all (fun v =>
    (terminalKeys.map J).contains (v.extractLsb' 0 4,0,v.extractLsb' 4 4) &&
    (terminalKeys.map J).contains (0,v.extractLsb' 0 4,v.extractLsb' 4 4)) := by
    unfold J
    native_decide
  have fst (u v : Nib) : (u ++ v).extractLsb' 0 4 = v := by bv_decide
  have snd (u v : Nib) : (u ++ v).extractLsb' 4 4 = u := by bv_decide
  have j : J (val g) ∈ terminalKeys.map J := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).2 with a|a
    · obtain ⟨z,b⟩ := Bool.and_eq_true_iff.mp a
      have k := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
        (List.all_eq_true.mp tab _ (List.contains_iff_mem.mp b))).1
      simpa only [J,face,beq_iff_eq.mp z,fst,snd] using k
    obtain ⟨z,b⟩ := Bool.and_eq_true_iff.mp a
    have k := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp tab _ (List.contains_iff_mem.mp b))).2
    simpa only [J,face,beq_iff_eq.mp z,fst,snd] using k
  obtain ⟨y,m,eq⟩ := List.mem_map.mp j
  have u : key y = y :=
    beq_iff_eq.mp (List.all_eq_true.mp
      (show terminalKeys.all (fun q => key q == q) by native_decide) _ m)
  have same : y = val g := by
    simp only [J,Prod.mk.injEq] at eq
    unfold key stripe at e u
    unfold nib at eq
    bv_decide
  exact same ▸ m

private theorem projectTerminals (p : Valid G)
    (t : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    (G.filter Triple.terminal).length ≤ 16 := by
  have s : (G.filter Triple.terminal).map val ⊆ terminalKeys := by
    intro y m
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,d⟩ := List.mem_filter.mp w
    have live := (Bool.and_eq_true_iff.mp d).1
    have a : charged g := by
      simp only [Triple.live,Triple.feed,Bool.and_eq_true,Bool.not_eq_true',
        Bool.and_eq_false_iff,Bool.or_eq_false_iff] at live
      have uv := live.2.resolve_left (by simp [live.1])
      have q : quiet (val g) = false := by simp [Triple.quiet,live.1]
      simp [charged,Seventh.incoming,q,uv.1,uv.2]
    obtain ⟨x,_,e⟩ := List.mem_map.mp (t.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,a⟩)))
    exact terminalIncluded d x e
  have nd : ((G.filter Triple.terminal).map val).Nodup :=
    (List.nodup_append.mp (MC.Dual.wiresND p.fr)).1.sublist (List.filter_sublist.map val)
  have := Sharing.length_le nd (fun _ m => s m)
  rw [List.length_map,show terminalKeys.length = 16 by native_decide] at this
  exact this

private def place (a : Nib) : Mask :=
  (if a.getLsbD 0 then MC.unit 7 else 0) ||| (if a.getLsbD 1 then MC.unit 15 else 0) |||
  (if a.getLsbD 2 then MC.unit 23 else 0) ||| (if a.getLsbD 3 then MC.unit 31 else 0)

private theorem onlyFour (p : Valid G) (k : (G.filter charged).length = 33)
    (t : ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key)) :
    (G.filter highOnly).length ≤ 4 := by
  let L : Word := ([7,11,13,14] : List Nib).map place
  have nd : ((G.filter highOnly).map val).Nodup :=
    (List.nodup_append.mp (MC.Dual.wiresND p.fr)).1.sublist (List.filter_sublist.map val)
  have subL : (G.filter highOnly).map val ⊆ L := by
    intro x h
    obtain ⟨g,w,rfl⟩ := List.mem_map.mp h
    obtain ⟨v,a⟩ := List.mem_filter.mp w
    have act0 : ¬act (val g) := by simpa using (Bool.and_eq_true_iff.mp a).2
    have pay : charged g := by
      simp only [Seventh.highOnly,Code.mix,Seventh.litQuiet,charged,Seventh.incoming] at a ⊢
      grind
    obtain ⟨y,_,e⟩ := List.mem_map.mp (t.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨v,pay⟩)))
    have vis : ¬quiet (val g) := by simpa using (Bool.and_eq_true_iff.mp pay).1
    have nz : nib 7 (val g) ≠ 0 := by
      unfold Triple.quiet at vis
      simp only [act0,Bool.not_false,Bool.true_and,beq_iff_eq] at vis
      unfold nib Triple.high stripe at *
      bv_decide
    have o : odd (val g) := by
      cases r : odd (val g)
      · have := evenPrice p (tailVal (List.mem_map_of_mem v)) act0 nz r;omega
      rfl
    have z : val g = place (nib 7 (val g)) := by
      unfold act at act0
      unfold key stripe at e
      unfold stripe at act0
      unfold place nib MC.unit
      bv_decide
    have tab : ∀ a : Nib, TwoGap.Shear.parity a = true → place a ∈ inputs ∨ place a ∈ L :=
      by unfold L; native_decide
    rw [z]
    apply (tab _ o).resolve_left
    intro h0; exact (List.nodup_append.mp (MC.Dual.wiresND p.fr)).2.2 _ (List.mem_map_of_mem v) _ h0 z
  have := subLen nd subL
  rw [List.length_map,show L.length = 4 by rfl] at this
  exact this

/-- A compact model at 33 has exactly 13 helpers. -/
theorem thirteen (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    13 ≤ (F.filter Triple.helper).length ∧
    ∃ G, Valid G ∧ (G.filter charged).length = 33 ∧ (G.filter highOnly).length = 4 ∧
      (G.filter Triple.live).length = 29 ∧ (G.filter Triple.helper).length = 13 ∧
      ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key) ∧
      ∀ x ∈ wires F, ¬quiet x → key x ∈ wires G := by
  obtain ⟨G,p,c,h,t,q⟩ := coverAt33 ok cap
  have := onlyFour p c t
  have := projectTerminals p t
  have := highFour p
  have := split_charge G
  have := Triple.extraCost G
  have := Triple.sixteen p
  exact ⟨by omega,G,p,c,by omega,by omega,by omega,t,q⟩

end ExactCharge
end
end MC.Cut.Strip.Fold.Triad.Exterior

