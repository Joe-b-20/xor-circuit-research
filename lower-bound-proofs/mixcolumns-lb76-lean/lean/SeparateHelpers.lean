import AlignSeparation
import OddMixed
import Charge32

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
open Triple (act quiet face)
open Seventh (highOnly)
open TwoGap (M)
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x : Mask}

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
      have q : quiet (val g) = false := by simp [quiet,live.1]
      simp [charged,Seventh.incoming,q,uv.1,uv.2]
    obtain ⟨x,_,e⟩ := List.mem_map.mp (t.subset
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,a⟩)))
    exact terminalIncluded d x e
  have nd : ((G.filter Triple.terminal).map val).Nodup :=
    (List.nodup_append.mp (MC.Dual.wiresND p.fr)).1.sublist (List.filter_sublist.map val)
  have := Sharing.length_le nd (fun _ m => s m)
  rw [List.length_map,show terminalKeys.length = 16 by native_decide] at this
  exact this

/-- Compact the circuit without changing any helper at a tight budget.
    Every terminal in the compact projection is one of sixteen keys. -/
theorem helperSeparated (p : Valid F) (n : (F.filter Triple.helper).length ≤ 10) :
    (M F 0 3).length = 0 := by
  obtain ⟨G,v,s⟩ := prep p
  have t := (s.filter charged).map val
  have u := s.filter Triple.helper
  obtain ⟨a,b⟩ := clean F
  have none (L : List Gate) (c : L.filter charged = []) : L.filter Triple.helper = [] := by
    rw [List.filter_eq_nil_iff] at c ⊢
    intro g m
    simpa using charges g (by simpa using c _ m)
  rw [List.filter_append,none _ a,List.nil_append,List.filter_append,none _ b,List.append_nil,
    filter_project _ (fun g => (fresh_part g).2)] at u
  rw [List.filter_append,a,List.nil_append,List.filter_append,b,List.append_nil,
    filter_project _ (fun g => (fresh_part g).1),List.map_map] at t
  have low := TwoGap.jointTen v
  have eq := u.eq_of_length_le (by rw [List.length_map];omega)
  have k := u.length_le
  rw [List.length_map] at k
  have term := projectTerminals (F:=F) v (by
    rw [List.map_map]
    have same : val ∘ part activeBits = key ∘ val := by
      funext g
      exact part_val _ _
    rwa [same] at t)
  have := Triple.extraCost G
  have sep := TwoGap.tenSeparated v (by omega)
  apply Nat.eq_zero_of_not_pos
  intro h
  obtain ⟨g,w⟩ := List.exists_mem_of_length_pos h
  obtain ⟨i,z⟩ := List.mem_filter.mp w
  obtain ⟨d,r⟩ := Bool.and_eq_true_iff.mp z
  obtain ⟨l,q⟩ := Bool.and_eq_true_iff.mp d
  have m : part activeBits g ∈ G.filter Triple.helper := by
    rw [eq]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨i,l⟩)
  obtain ⟨j,y⟩ := List.mem_filter.mp m
  have lowBits : nib 0 (val (part activeBits g)) = nib 0 (val g) ∧
      nib 3 (val (part activeBits g)) = nib 3 (val g) := by
    rw [part_val]
    unfold nib activeBits stripe
    bv_decide
  have mem : part activeBits g ∈ M G 0 3 := List.mem_filter.mpr
    ⟨j,by simp only [lowBits.1,lowBits.2,y,q,r,Bool.true_and]⟩
  have := List.length_pos_of_mem mem
  omega

/-- A conflict on a tight eleven-helper circuit with few high-only
    gates would retain a mixed helper after lowering the cost to ten. -/
theorem elevenHigh (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11) :
    7 ≤ (F.filter highOnly).length := by
  apply Nat.le_of_not_gt
  intro h
  have d : (F.filter highOnly).length ≤ 6 := by omega
  obtain ⟨x,y,w⟩ := TwoGap.Shear.conflictHi p d
  obtain ⟨G,q⟩ := TwoGap.Shear.cutAt p n w
  have := helperSeparated q.valid q.cost
  have := q.mixed n (show Triple.Pair 0 3 from .inl ⟨rfl,rfl⟩)
  have := TwoGap.Shear.fourOddMixed p d n
  omega

theorem only32 (p : Valid F) (n : (F.filter charged).length ≤ 32) :
    (F.filter Triple.helper).length = 12 ∧ (F.filter highOnly).length = 4 := by
  rcases (equality32 p n).2 with x|x
  · have := elevenHigh p (by omega)
    omega
  exact x

end
end MC.Cut.Strip.Fold.Triad.Exterior
