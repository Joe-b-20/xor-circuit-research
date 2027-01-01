import ArchShield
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
variable {w : Nat} {X Y : Mask}
namespace Bridge
def repairAt (s t : Nat) (f : Nib) (i : Nat) :=
  if block i = s then 0 else ((primary (col i)).filter (fun x => dot f (nib t x))).length

theorem Protected.run (q : Protected F s t T) (c : dot f (nib t T)) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ P, Build F P ∧ Images F P (project t T f) ∧
    (∀ x ∈ wires G, Have F P x (image F s (project t T f) x)) ∧
    Bundle.totalCost P + (G.filter (spare F s T)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤
      kept F + (extra (book F t) (nib t T) f).length + G.length := by
  induction G with
  | nil =>
    obtain ⟨P,b,e,z⟩ := supply q.good q.pos q.st q.lane f
    exact ⟨P,b,e,fun _ m => given b e _ _ ((stageInfo q.good.fr).1 m),z⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨P,b,e,a,d⟩ := ih o sb
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬spare F s T g := by simp [spare,n]
      refine ⟨P,b,e,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact given b e _ _ n
        exact a _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,h,k,z⟩ := q.next c b e m n (a _ u) (a _ v)
    refine ⟨Q,c1,fun _ m => h.base (e _ m),?_,?_⟩
    · intro x j;rcases List.mem_cons.mp j with rfl|j
      · exact k
      exact (a _ j).more h
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at z ⊢ <;> omega

theorem Protected.patch (q : Protected F s t T) (f : Nib) (si : i ∈ positions) :
    Patch F (image F s (project t T f)) i (repairAt s t f i) := by
  let ρ := image F s (project t T f)
  have key (x) (m : x ∈ wrong ρ i) : diff ρ x ∈ stockFor F ρ i := by
    have d := bne_iff_ne.mp (List.mem_filter.mp m).2
    have e : ρ x = x ∨ ρ x = x ^^^ T := by
      unfold ρ image mode project;split
      · exact .inl rfl
      split <;> simp
    have z : diff ρ x = T := by rw [Harbor.diff,e.resolve_left d];bv_decide
    rw [z];exact List.mem_append_right _ (List.mem_cons_of_mem _ q.st)
  have h := byKeys (G:=[]) (fun _ => haveOutput q.good ρ si) True.intro key
  obtain ⟨K,y,k,u⟩ := h
  have d (x) (m : x ∈ wrong ρ i) : ¬(block i = s) ∧ dot f (nib t x) := by
    obtain ⟨a,b⟩ := List.mem_filter.mp m
    have h := bne_iff_ne.mp b
    constructor
    · intro e
      exact h (if_pos (show shield F s x from ⟨i,si,e,selected a⟩))
    apply Classical.byContradiction;intro l
    apply h;unfold ρ image mode project;rw [if_neg l];simp
  refine ⟨K,y,?_,u⟩
  change K.length ≤ 0 + (wrong ρ i).length at k
  have nd := (Ripple.outputFacts si).1
  have w : wrong ρ i ⊆ (primary (col i)).filter (fun x => dot f (nib t x)) :=
    fun _ m => List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,(d _ m).2⟩
  unfold repairAt;split
  next x =>
    have z : wrong ρ i = [] := List.eq_nil_iff_forall_not_mem.mpr fun _ m => (d _ m).1 x
    rw [z,List.length_nil] at k;omega
  have e := subLen (show (wrong ρ i).Nodup from nd.filter _) w
  omega


theorem Protected.price (q : Protected F s t T) (c : dot f (nib t T)) :
    88 + (F.filter (spare F s T)).length ≤
      F.length + (extra (book F t) (nib t T) f).length + (positions.map (repairAt s t f)).sum := by
  obtain ⟨P,b,_,l,k⟩ := q.run c q.good.ok.1 (List.Subset.refl _)
  change Bundle.totalCost P + _ + kept F ≤ _ at k
  have h := b.finish l (B:=repairAt s t f) (fun _ => q.patch f)
  omega

end Bridge

end
end MC.Cut.Strip.Fold
