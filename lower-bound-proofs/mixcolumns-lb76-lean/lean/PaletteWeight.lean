import PaletteBound

namespace MC.Cut.Strip.Fold.Triad.Exterior.Palette
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open TwoHoles
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {T U : List Nib} {r : Nib}

theorem nodup_uniq (T : List Nib) : (uniq T).Nodup := by
  induction T with
  | nil => simp [uniq]
  | cons a T ih =>
    rw [uniq]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨fun m => h (List.contains_iff_mem.mpr (mem_uniq.mp m)),ih⟩

def demand (r : Nib) (f : Nat → Bool) : List Nib :=
  uniq ((r::axes8.map (fun i => if f i then columnSig i ^^^ r else columnSig i)).filter
    (fun x => !cheap.contains x))

theorem demand_bound (p : Reach T U) (h : r ∈ U) (f : Nat → Bool)
    (m : ∀ i ∈ axes8, (if f i then columnSig i ^^^ r else columnSig i) ∈ U) :
    (demand r f).length ≤ 5 := by
  apply cap p _ (nodup_uniq _)
  · intro x hx
    rcases List.mem_cons.mp (List.mem_filter.mp (mem_uniq.mp hx)).1 with rfl|e
    · exact h
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
    exact m i hi
  intro x hx c
  have no := (List.mem_filter.mp (mem_uniq.mp hx)).2
  rw [List.contains_iff_mem.mpr (show x ∈ cheap from c)] at no
  contradiction

theorem roles (p : Reach T U) (h : r ∈ U) (f : Nat → Bool)
    (m : ∀ i ∈ axes8, (if f i then columnSig i ^^^ r else columnSig i) ∈ U) :
    r = 5 ∨ r = 10 ∨ r = 15 := by
  apply result p h
  rw [← show axes8.map columnSig = [9,3,6,12,14,13,11,7] by native_decide]
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  have q := m i hi
  split at q
  · exact .inr q
  · exact .inl q

/-- Enumerate just the eight bits touched by these rows. -/
def sample (a b c d e f g h : Bool) : Nat → Bool
  | 1 => a
  | 9 => b
  | 17 => c
  | 25 => d
  | 2 => e
  | 10 => f
  | 18 => g
  | _ => h

def allowed (r : Nib) (x y : Nat) : Prop :=
  (4 ≤ x+y ∧ 2 ≤ y ∧ (y = 2 → x = 2) ∧
  (r ≠ 15 → 1 ≤ x ∧ x ≤ 3 ∧ x+y ≤ 6 ∧ (y = 4 → x = 2)))

instance (r : Nib) (x y : Nat) : Decidable (allowed r x y) := by
  unfold allowed
  infer_instance

theorem weightsTable : ∀ r : Nib, r = 5 ∨ r = 10 ∨ r = 15 →
    ∀ a b c d e f g h : Bool,
    let q := sample a b c d e f g h
    (demand r q).length ≤ 5 → allowed r ((axes 1).filter q).length ((axes 2).filter q).length :=
  by native_decide

theorem weightConstraints (p : Reach T U) (h : r ∈ U) (z : Mask)
    (m : ∀ i ∈ axes8, (if z.getLsbD i then columnSig i ^^^ r else columnSig i) ∈ U) :
    allowed r ((axes 1).filter z.getLsbD).length ((axes 2).filter z.getLsbD).length := by
  let q := sample (z.getLsbD 1) (z.getLsbD 9) (z.getLsbD 17) (z.getLsbD 25)
    (z.getLsbD 2) (z.getLsbD 10) (z.getLsbD 18) (z.getLsbD 26)
  have e : ∀ i ∈ axes8, q i = z.getLsbD i := by
    intro i hi
    simp only [axes8,axes,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with (rfl|rfl|rfl|rfl)|(rfl|rfl|rfl|rfl) <;> rfl
  have k := roles p h z.getLsbD m
  have m' : ∀ i ∈ axes8, (if q i then columnSig i ^^^ r else columnSig i) ∈ U := by
    intro i hi
    rw [e i hi]
    exact m i hi
  have b := demand_bound p h q m'
  have w : allowed r ((axes 1).filter q).length ((axes 2).filter q).length :=
    weightsTable r k _ _ _ _ _ _ _ _ b
  rw [List.filter_congr (show ∀ i ∈ axes 1, q i = z.getLsbD i from
      fun i hi => e i (List.mem_append_left _ hi)),
    List.filter_congr (show ∀ i ∈ axes 2, q i = z.getLsbD i from
      fun i hi => e i (List.mem_append_right _ hi))] at w
  exact w

theorem displacement (p : Reach T U) (h : r ∈ U) (z : Mask)
    (m : ∀ i ∈ axes8, (if z.getLsbD i then columnSig i ^^^ r else columnSig i) ∈ U) :
    4 ≤ (axes8.filter z.getLsbD).length ∧ 2 ≤ ((axes 2).filter z.getLsbD).length := by
  have w := weightConstraints p h z m
  rw [axes8,List.filter_append,List.length_append]
  exact ⟨w.1,w.2.1⟩

end MC.Cut.Strip.Fold.Triad.Exterior.Palette
