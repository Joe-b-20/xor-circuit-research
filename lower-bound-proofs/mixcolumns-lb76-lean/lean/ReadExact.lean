import ForestCertificate
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

/-- Every incoming edge touching stripes 1 or 2 is either an input or an
earlier row of column 2 when there are no auxiliary gates of that type. -/
theorem zeroAuxLabels (p : Valid F) (z : (F.filter aux2).length = 0)
    (eq : L.map Prod.snd = Exterior.labels F) :
    ∀ a ∈ L, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0 := by
  intro a ha
  obtain ⟨w,q⟩ := labelQuiet p (eq ▸ List.mem_map_of_mem (f := Prod.snd) ha)
  rcases List.mem_append.mp w with h|h
  · obtain ⟨g,k,e⟩ := List.mem_map.mp h
    by_cases m : a.2 ∈ primary (col 2)
    · exact .inr (.inl m)
    by_cases n : a.2 &&& in12 = 0
    · exact .inr (.inr n)
    have d : aux2 g := by simp [aux2, e, q, m]; exact n
    have pos := List.length_pos_of_mem (List.mem_filter.mpr ⟨k,d⟩)
    omega
  exact .inl h

/-- Each past row is charged once. Only the remaining incoming edges can
contribute direct reads at the eight coordinates. -/
theorem exactReadsBudget (p : Valid F) (z : (F.filter aux2).length = 0)
    (eq : L.map Prod.snd = Exterior.labels F) :
    7 + countOn (pureInputs L) axes8 + (pastRows L).length ≤
      (F.filter Seventh.incoming).length := by
  have w := zeroAuxLabels p z eq
  have span : Exterior.labels F ⊆ sums (L.map Prod.snd) := by
    rw [← eq]
    exact fun _ m => sumsContains m
  have sz := sevenOutside p w span
  have ct := allAxes (pureIn w)
  have le := congrArg List.length eq
  rw [Exterior.labels,List.length_map,List.length_map] at le
  have split := elems L
  omega

theorem exactReads (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) (z : (F.filter aux2).length = 0)
    (eq : L.map Prod.snd = Exterior.labels F) (i : Nat) (mi : i ∈ axes8) :
    reads (atBit L i) = 0 ∨ reads (atBit L i) ∈ L.map Prod.fst := by
  obtain ⟨nd,mem⟩ := Exterior.safeLabels p out num
  rw [←eq] at nd mem
  have w := zeroAuxLabels p z eq
  have same (a : Nib × Mask) (m : a ∈ atBit L i) : a.2 = MC.unit i := by
    obtain ⟨h,b⟩ := List.mem_filter.mp m
    rw [← filteredEq L i mi] at m
    have y := (List.mem_filter.mp (List.mem_filter.mp m).1).2
    have u := (mem _ (List.mem_map_of_mem h)).2.2
    have s := (w _ h).resolve_right (fun v => bne_iff_ne.mp y (v.resolve_left u))
    rcases List.mem_append.mp mi with r|r
    · exact (axisInfo (t:=1) (by decide) r).2.1 _ s b
    exact (axisInfo (t:=2) (by decide) r).2.1 _ s b
  have uniq : ((atBit L i).map Prod.snd).Nodup :=
    (List.Sublist.map Prod.snd (List.filter_sublist (l:=L) (p:=fun a : Nib × Mask => a.2.getLsbD i))).nodup (srcND nd)
  match t : atBit L i with
  | [] => left; rfl
  | [a] =>
    have h : a ∈ atBit L i := by simp [t]
    right
    rw [reads,reads,Exterior.zerosR]
    exact List.mem_map_of_mem (List.mem_filter.mp h).1
  | a::b::T =>
    have x := same a (by simp [t])
    have y := same b (by simp [t])
    rw [t,List.map_cons,List.map_cons] at uniq
    exact False.elim ((List.nodup_cons.mp uniq).1 (List.mem_cons.mpr (.inl (x.trans y.symm))))

theorem exactReadsCheap (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) (z : (F.filter aux2).length = 0)
    (eq : L.map Prod.snd = Exterior.labels F) (i : Nat) (mi : i ∈ axes8) :
    Exterior.cheap (reads (atBit L i)) (L.map Prod.fst) := by
  rcases exactReads p out num z eq i mi with h|h
  · exact .inl (h ▸ List.mem_cons_self)
  exact .inr h

#print axioms exactReads
#print axioms exactReadsBudget
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
