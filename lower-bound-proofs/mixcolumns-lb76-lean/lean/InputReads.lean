import UniqueInputs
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

/-- The unique input label is also the only contributor to the signature
    at this coordinate, with no dependence on how the requests were routed. -/
theorem exactReadRecordAvoid (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, val g ∉ labels F)
    (eq : L.map Prod.snd = labels F) (i : Nat) (mi : i ∈ axes8) :
    atBit L i = [(TwoHoles.reads (atBit L i),MC.unit i)] := by
  obtain ⟨_,h,_⟩ := forcedLabelBit p out eq i mi
  have has : ∃ a ∈ L, a.2.getLsbD i := by
    obtain ⟨q,b⟩ := List.mem_filter.mp h
    exact ⟨_,(List.mem_filter.mp (List.mem_filter.mp q).1).1,b⟩
  have same : ∀ a ∈ atBit L i, a.2 = MC.unit i := by
    intro a ma
    obtain ⟨m,b⟩ := List.mem_filter.mp ma
    exact inputBitAvoid p out num bad i mi (by rw [←eq];exact List.mem_map_of_mem m) b
  have uniq : ((atBit L i).map Prod.snd).Nodup := by
    apply (List.Sublist.map Prod.snd (List.filter_sublist (l:=L)
      (p:=fun a : Nib × Mask => a.2.getLsbD i))).nodup
    rw [eq]
    exact srcND (safeLabels p out num).1
  match t : atBit L i with
  | [] =>
    obtain ⟨a,h,v⟩ := has
    have u : a ∈ atBit L i := List.mem_filter.mpr ⟨h,v⟩
    rw [t] at u
    contradiction
  | [a] =>
    have s := same a (by simp [t])
    rw [TwoHoles.reads,TwoHoles.reads,zerosR,←s]
  | a::b::T =>
    have x := same a (by simp [t])
    have y := same b (by simp [t])
    rw [t,List.map_cons,List.map_cons] at uniq
    exact False.elim ((List.nodup_cons.mp uniq).1 (List.mem_cons.mpr (.inl (x.trans y.symm))))

theorem exactReadRecord (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1)
    (eq : L.map Prod.snd = labels F) (i : Nat) (mi : i ∈ axes8) :
    atBit L i = [(TwoHoles.reads (atBit L i),MC.unit i)] :=
  exactReadRecordAvoid p out num (avoidCancelled p out num bad) eq i mi

theorem exactReadsMemAvoid (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, val g ∉ labels F)
    (eq : L.map Prod.snd = labels F) (i : Nat) (mi : i ∈ axes8) :
    TwoHoles.reads (atBit L i) ∈ L.map Prod.fst := by
  have w : (TwoHoles.reads (atBit L i),MC.unit i) ∈ atBit L i :=
    (List.mem_singleton.mpr rfl : _ ∈ [(TwoHoles.reads (atBit L i),MC.unit i)]) |>
      fun h => Eq.mpr (congrArg (fun s => (TwoHoles.reads (atBit L i),MC.unit i) ∈ s) (exactReadRecordAvoid p out num bad eq i mi)) h
  exact List.mem_map_of_mem (List.mem_filter.mp w).1

theorem exactReadsMemOf (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1)
    (eq : L.map Prod.snd = labels F) (i : Nat) (mi : i ∈ axes8) :
    TwoHoles.reads (atBit L i) ∈ L.map Prod.fst :=
  exactReadsMemAvoid p out num (avoidCancelled p out num bad) eq i mi

#print axioms exactReadsMemOf
end MC.Cut.Strip.Fold.Triad.Exterior
