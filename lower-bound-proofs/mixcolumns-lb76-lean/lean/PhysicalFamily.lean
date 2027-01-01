import StripeTotal
import IslandCharge
import StageTriple
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

variable {C D : List Nat}

def activePair (k r : Nat) (g : Gate) := active k g || active r g

theorem physicalFamily (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (t : D ⊆ positions) (d : (targets D).Nodup)
    (e : ∀ j ∈ D, ∀ i ∈ C, block j ≠ block i)
    (k r : Nat) (o : ∀ i ∈ C, Lens.window i &&& (stripe k ||| stripe r) = 0)
    (w : (targets D).all (fun x => x &&& (stripe k ||| stripe r) == 0)) :
    kept F + (C.map (Bundle.size (plan F))).sum + (F.filter (activePair k r)).length + 4 * D.length ≤
      F.length + Joint.paid F k + (if r = k then 0 else Joint.paid F r) := by
  let Q := fun g : Gate => activePair k r g && !(stage F).contains (val g)
  let R := fun g : Gate => (targets D).contains (val g)
  have on (g) : activePair k r g ↔ val g &&& (stripe k ||| stripe r) ≠ 0 := by
    simp only [activePair,active,Bool.or_eq_true,bne_iff_ne]
    bv_decide
  have b := separate p s n c (fun g => Q g || R g) (by
    intro g m q
    rcases Bool.or_eq_true_iff.mp q with l|h
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp l
      have v : val g ∉ stage F := by simpa using v
      rintro (a|⟨i,a,z⟩)
      · exact v a
      have y := inside p s c m a z
      have j := o i a
      unfold seeAt at y
      exact (on _).mp u (by bv_decide)
    obtain ⟨j,a,f⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp h)
    exact noOther p s c m (t a) (e j a) f)
  have nd : targets D ⊆ (F.filter R).map val := by
    intro x a
    obtain ⟨j,u,q⟩ := List.mem_flatMap.mp a
    have y := p.ok.2 x ((Zones.zoneSeeds _ (t u)).2.2 q)
    have z : x ∉ inputs := by
      have l : ∀ j ∈ positions, (primary (col j)).all (fun z => !inputs.contains z) = true := by native_decide
      simpa using List.all_eq_true.mp (l _ (t u)) _ q
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp y).resolve_right z)
    exact List.mem_map_of_mem (f:=val) (List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr a⟩)
  have u := MC.Sharing.length_le (ys:=(F.filter R).map val) d (fun _ m => nd m)
  rw [targetsLen,List.length_map] at u
  have eq : ∀ G : List Gate, (G.filter (fun g => Q g || R g)).length =
      (G.filter Q).length + (G.filter R).length := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      have v : Q g → R g → False := fun l h =>
        (on _).mp (Bool.and_eq_true_iff.mp l).1 (beq_iff_eq.mp (List.all_eq_true.mp w _ (List.contains_iff_mem.mp h)))
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      cases h : Q g <;> cases a : R g <;> simp [h,a] at v ⊢ <;> omega
  have cnt : ∀ G : List Gate, (G.filter (activePair k r)).length ≤ (G.filter Q).length +
      (G.filter (Joint.used (stage F) k)).length +
      (if r = k then 0 else (G.filter (Joint.used (stage F) r)).length) := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      have z : activePair k r g → Q g ∨ Joint.used (stage F) k g ∨
          (r ≠ k ∧ Joint.used (stage F) r g) := by
        intro y
        by_cases v : val g ∈ stage F
        · right
          rcases Bool.or_eq_true_iff.mp y with l|h
          · exact .inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr v,l⟩)
          by_cases b : r = k
          · subst r;exact .inl (Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr v,h⟩)
          exact .inr ⟨b,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr v,h⟩⟩
        exact .inl (Bool.and_eq_true_iff.mpr ⟨y,by simpa using v⟩)
      grind only [List.length_cons]
  rw [eq] at b
  have := planSize F C
  have := cnt F
  unfold Joint.paid
  omega
end
end MC.Cut.Strip.Fold.Triad.Physical
