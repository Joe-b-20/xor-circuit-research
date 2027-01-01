import EchoCore
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def corrections (T : Mask) (f : Mask → Bool) (L : Word) :=
  (L.filter f).map fun x => (movedBy T f x,T)

theorem repair (t : T ∈ I) (v : ∀ x ∈ J, movedBy T f x ∈ I) :
    containsAll I (corrections T f J) ∧ J ⊆ (corrections T f J).map val ++ I := by
  constructor
  · apply Trail.together
    intro g m
    obtain ⟨x,n,rfl⟩ := List.mem_map.mp m
    exact ⟨v _ (List.mem_filter.mp n).1,t⟩
  intro x m
  by_cases z : f x
  · have a : x ∈ J.filter f := List.mem_filter.mpr ⟨m,z⟩
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,List.mem_map_of_mem a,
      by simp [val,movedBy,z];bv_decide⟩)
  exact List.mem_append_right _ (by simpa [movedBy,z] using v _ m)

/-- A group, together with its receiver when it has one. -/
def region (j i : Nat) := i = j ∨ (dropHigh i ∧ i-1 = j)
instance (j i : Nat) : Decidable (region j i) := by unfold region;infer_instance

def solution (P : Bundle.Plan) (j : Nat) (T : Mask) (b f : Mask → Bool) : Bundle.Plan :=
  ⟨P.root,fun i =>
    if region j i then
      corrections T f (primary (col i)) ++ rewriteRun (Bundle.supply P j) T b f (P.run i)
    else P.run i⟩

structure Setup (P : Bundle.Plan) (j : Nat) (T : Mask) (b f : Mask → Bool) : Prop where
  ok : Bundle.Valid P
  pos : j ∈ positions
  inView : seeAt j T = T
  opt : Choices (Bundle.supply P j) T b
  init : ∀ x ∈ Bundle.supply P j, f x = false

theorem rootSupply (P : Bundle.Plan) (j i : Nat) (T : Mask) (b f : Mask → Bool)
    (v : i = j ∨ ¬region j i) :
    Bundle.supply (solution P j T b f) i = Bundle.supply P i := by
  by_cases d : dropHigh i
  · have n : ¬region j (i-1) := by
      rintro (e|e)
      · have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
        rcases v with v|v
        · omega
        exact v (.inr ⟨d,e⟩)
      exact (prevPlain d).1 e.1
    simp only [Bundle.supply,Bundle.carry,Bundle.direct,solution,if_neg n]
  rw [Bundle.plain _ d,Bundle.plain _ d];rfl

def Solved (P : Bundle.Plan) (j i : Nat) (T : Mask) (b f : Mask → Bool) :=
  let Q := solution P j T b f
  containsAll (Bundle.supply Q i) (Q.run i) ∧ primary (col i) ⊆ Bundle.stock Q i ∧
    ∀ x ∈ Bundle.stock P i, movedBy T f x ∈ Bundle.stock Q i

theorem inside (a : Setup P j T b f) (s : i ∈ positions) (d : region j i)
    (m : Bundle.supply P j ⊆ Bundle.supply (solution P j T b f) i)
    (v : ∀ x ∈ Bundle.supply P i, movedBy T f x ∈ Bundle.supply (solution P j T b f) i) :
    Solved P j i T b f := by
  obtain ⟨w,r⟩ := replay a.opt a.init m v (a.ok.ready _ s)
  have e := repair (List.mem_append_right _ (m a.opt.1)) (J:=primary (col i))
    (f:=f) (fun _ n => r _ (a.ok.out _ s n))
  have y : (solution P j T b f).run i =
      corrections T f (primary (col i)) ++ rewriteRun (Bundle.supply P j) T b f (P.run i) :=
    if_pos d
  unfold Solved;dsimp only
  rw [Bundle.stock,y,List.map_append,List.append_assoc]
  exact ⟨Supply.appendRun w e.1,e.2,fun _ h => List.mem_append_right _ (r _ h)⟩

theorem Setup.start (a : Setup P j T b f) : Solved P j j T b f := by
  apply inside a a.pos (.inl rfl)
  · rw [rootSupply _ _ _ _ _ _ (.inl rfl)];exact List.Subset.refl _
  intro x m
  rw [rootSupply _ _ _ _ _ _ (.inl rfl)]
  simpa [movedBy,a.init x m] using m

end
end MC.Cut.Strip.Echo
