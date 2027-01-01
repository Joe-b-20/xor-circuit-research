import EchoVisible
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def zone (F : List Gate) (j : Nat) (g : Gate) :=
  ∃ i ∈ usesAt F g, region j i
def band (F : List Gate) (j : Nat) :=
  ((Routes.shared F).filter (fun g => decide (zone F j g))).map val

theorem member : x ∈ band F j ↔
    ∃ g ∈ F, 1 < weightAt F g ∧ zone F j g ∧ val g = x := by
  simp [band,sharedMem,and_assoc]

theorem bandND (p : Valid F) (j : Nat) : (band F j).Nodup := by
  refine injMapND (((gatesND p.fr).filter _).filter _) ?_
  intro g m k y e
  exact sameGate p.fr (sharedMem.mp (List.mem_filter.mp y).1).1
    (sharedMem.mp (List.mem_filter.mp m).1).1 e

theorem baseFlip (q : Exact F T r) (w : Prepared F T H)
    (m : g ∈ F) (e : 1 < weightAt F g) (u : i ∈ usesAt F g)
    (v : seeAt j T = T) (l : region j i) :
    val g ^^^ T ∈ Bundle.supply (model F H) j := by
  have s := (List.mem_filter.mp u).1
  rcases l with rfl|⟨d,rfl⟩
  · exact available q w m e s (used u) v
  have vi := visibleUp v (.inr ⟨d,rfl⟩)
  obtain ⟨a,k,y⟩ := orient q m e
  obtain rfl := cleanOnly q y u vi
  have t := (List.mem_filter.mp y.2.2.1).1
  have ne : block a ≠ block i := by
    intro h
    rcases sameBlock t s y.2.2.2.2.1 h with ⟨_,rfl⟩|⟨d2,rfl⟩
    · have b := y.2.2.2.2.2.1;have n := q.nz
      unfold Flow.rest seeAt at b;unfold seeAt at v;bv_decide
    exact (prevPlain d2).1 d
  obtain ⟨b,h⟩ := bitOf q.nz
  have reg : block a = r := regionMark q (y.outside h)
  have c := q.clean s (fun h => ne (reg.trans h.symm))
  have z := crossReach q.valid t s ne c (tailVal (List.mem_map_of_mem m))
    (used y.2.2.1) (used u) (projNZ q y)
  have eq : val g ^^^ T = seeAt a (val g) := by rw [←y.2.2.2.2.2.1,Flow.rest];bv_decide
  exact List.mem_cons_of_mem _ (List.mem_append_left _ (w.full _ m (eq.symm ▸ z)))

theorem allSwitches (q : Exact F T r) (w : Prepared F T H) (v : seeAt j T = T) :
    Choices (Bundle.supply (model F H) j) T (band F j).contains ∧
    band F j ⊆ (jobs (model F H) j).map val := by
  have aux (x) (a : x ∈ band F j) :
      (x ∉ Bundle.supply (model F H) j ∧ x ^^^ T ∈ Bundle.supply (model F H) j) ∧
      x ∈ (jobs (model F H) j).map val := by
    obtain ⟨g,m,e,⟨i,u,l⟩,rfl⟩ := member.mp a
    obtain ⟨n,b⟩ := fullRun q w m e u (visibleUp v l)
    refine ⟨⟨?_,baseFlip q w m e u v l⟩,?_⟩
    · rcases l with rfl|⟨d,rfl⟩
      · exact n
      rw [Bundle.plain _ (prevPlain d).1]
      obtain ⟨_,_,o⟩ := orient q m e
      exact fun h => notPure q o w.pool.fr ((List.mem_cons.mp h).resolve_left (Flow.nonzero q.valid u))
    obtain ⟨h,y,z⟩ := List.mem_map.mp b
    exact List.mem_map.mpr ⟨h,List.mem_flatMap.mpr ⟨i,(List.mem_filter.mp u).1,by rw [if_pos l];exact y⟩,z⟩
  exact ⟨⟨List.mem_cons_of_mem _ (List.mem_append_left _ (w.pool.cover q.base)),
    fun x h => (aux x (List.contains_iff_mem.mp h)).1⟩,fun _ h => (aux _ h).2⟩

end
end MC.Cut.Strip.Echo
