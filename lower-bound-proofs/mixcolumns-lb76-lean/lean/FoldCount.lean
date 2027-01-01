import FoldPaths
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
theorem Net.count (q : Net F r t W) (b : ¬Forked F r) :
    (targets F r t).length ≤ (arrivals F r).length := by
  let S := F.filter fun g => decide (splitAtMask F r t (val g))
  let A := (arrivals F r).map Prod.snd
  let M := S.filter fun g => decide (g ∉ A)
  let L := S.filter fun g => decide (g ∈ A)
  have nd : S.Nodup := (gatesND q.prof.ok.fr).filter _
  have desc (g) (m : g ∈ S) : g ∈ F ∧ splitAtMask F r t (val g) :=
    ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩
  have ex (g) : ∃ h, g ∈ M → h ∈ S ∧ Child h g := by
    by_cases m : g ∈ M
    · obtain ⟨v,e⟩ := List.mem_filter.mp m
      obtain ⟨y,z⟩ := desc _ v
      obtain ⟨h,a,k,l⟩ := q.start y z (of_decide_eq_true e)
      exact ⟨_,fun _ => ⟨List.mem_filter.mpr ⟨a,decide_eq_true k⟩,l⟩⟩
    exact ⟨g,fun u => (m u).elim⟩
  let f := fun g => Classical.choose (ex g)
  have spec (g) (u : g ∈ M) : f g ∈ S ∧ Child (f g) g :=
    Classical.choose_spec (ex g) u
  have free : (M.map f ++ tails F r t).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND (nd.filter _) ?_,(gatesND q.prof.ok.fr).filter _,?_⟩
    · intro g m k n e
      obtain ⟨a,c⟩ := desc _ (spec g m).1
      obtain ⟨u,v⟩ := desc _ (List.mem_filter.mp m).1
      obtain ⟨w,z⟩ := desc _ (List.mem_filter.mp n).1
      obtain ⟨i,s,d⟩ := q.locate u v.1
      obtain ⟨j,l,y⟩ := q.locate w z.1
      exact q.unique b a c u s d (spec g m).2 w l y (e.symm ▸ (spec k n).2)
    intro h m k n a
    subst k
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,z⟩ := desc _ (List.mem_filter.mp u).1
    exact (of_decide_eq_true (List.mem_filter.mp n).2).2 ⟨g,v,z,(spec g u).2⟩
  have l : M.map f ++ tails F r t ⊆ S := by
    intro h n
    rcases List.mem_append.mp n with m|m
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
      exact (spec g u).1
    obtain ⟨a,k⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨a,decide_eq_true (of_decide_eq_true k).1⟩
  have a := subLen free l
  rw [List.length_append,List.length_map] at a
  have z := subLen (show L.Nodup from nd.filter _) (show L ⊆ A from
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  have length : M.length + L.length = S.length := by
    unfold M L;generalize S = G
    induction G with
    | nil => rfl
    | cons g G ih => by_cases k : g ∈ A <;> simp [k] at ih ⊢ <;> omega
  unfold A at z;rw [List.length_map] at z
  rw [targets,List.length_map];omega

def stableGates (F : List Gate) (r t : Nat) (G : List Gate) :=
  G.filter fun g => decide (fixed F r t (val g))

theorem Net.inject (q : Net F r t W) :
    kept F + (leftOver F (cut F r t)).length + (stableGates F r t F).length ≤ F.length := by
  let L := F.filter fun g => (stage F).contains (val g)
  let M := (leftOver F (cut F r t)).map Prod.snd
  let N := stableGates F r t F
  have p := q.prof.ok
  have one (a : Spot) (m : a ∈ leftOver F (cut F r t)) :
      a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ ¬omitted (cut F r t) a.1 a.2 := by
    obtain ⟨b,c⟩ := List.mem_filter.mp m
    exact ⟨(spotMem b).1,(spotMem b).2,of_decide_eq_true c⟩
  have nd : (L ++ M).Nodup := by
    refine List.nodup_append.mpr ⟨(gatesND p.fr).filter _,
      injMapND ((slotsDistinct p).filter _) ?_,?_⟩
    · rintro ⟨i,g⟩ m ⟨j,h⟩ n e
      change g = h at e;subst h
      obtain ⟨a,b,c⟩ := one _ m
      obtain ⟨_,d,k⟩ := one _ n
      exact Prod.ext (q.once _ a _ b _ d c k) rfl
    intro g m h n e
    subst h
    obtain ⟨a,y,rfl⟩ := List.mem_map.mp n
    exact nonstage (one a y).2.1 (List.contains_iff_mem.mp (List.mem_filter.mp m).2)
  have nd1 : (L ++ M ++ N).Nodup := by
    refine List.nodup_append.mpr ⟨nd,(gatesND p.fr).filter _,?_⟩
    intro g m h n e;subst h
    obtain ⟨a,u⟩ := List.mem_filter.mp n
    obtain ⟨v,w⟩ := of_decide_eq_true u
    rcases List.mem_append.mp m with m|m
    · exact v.1 (List.contains_iff_mem.mp (List.mem_filter.mp m).2)
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp m
    obtain ⟨m,s,d⟩ := one _ y
    have t1 := (List.mem_filter.mp s).1
    have t2 : val x.2 ∈ wires F := tailVal (List.mem_map_of_mem m)
    apply d;refine ⟨v,?_⟩
    by_cases b : block x.1 = r
    · exact q.mask t1 b t2 v.1 (used s)
    exact (q.light t1 b t2 v.1 (used s)).trans w.symm
  have v : L ++ M ++ N ⊆ F := by
    intro g m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with a|a
      · exact (List.mem_filter.mp a).1
      obtain ⟨x,y,rfl⟩ := List.mem_map.mp a
      exact (one x y).1
    exact (List.mem_filter.mp m).1
  have a := subLen nd1 v
  unfold M at a
  rw [List.length_append,List.length_append,List.length_map] at a
  exact a

end
end MC.Cut.Strip.Fold
