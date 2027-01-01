import StagePair
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

def localPool (F : List Gate) (i : Nat) :=
  (0:Mask) :: ((wires F).filter (fun x => (stage F).contains x && x &&& stripe i != 0))

theorem poolCount (p : Valid F) (s : i ∈ positions) :
    (localPool F i).length = paid F i + 5 := by
  have t : ∀ j ∈ positions, (inputs.filter (fun x => x &&& stripe j != 0)).length = 4 := by
    native_decide
  have e : (inputs.filter fun x => (stage F).contains x && x &&& stripe i != 0) =
      inputs.filter (fun x => x &&& stripe i != 0) := by
    apply List.filter_congr
    intro x m
    simp [(stageInfo p.fr).1 m]
  rw [localPool,List.length_cons,wires,List.filter_append,List.filter_map,List.length_append,
    List.length_map,e,t i s]
  rfl

theorem poolOK (p : Least F) (s : i ∈ positions) :
    (localPool F i).Nodup ∧ ∀ x ∈ localPool F i, x ∈ 0 :: stage F ∧ localTo i x := by
  have h := MC.Ports.notZero (asRun p.valid.ok) p.valid.fr (leastBoth ⟨p.valid.ok,p.shortest⟩)
  constructor
  · exact List.nodup_cons.mpr ⟨fun m => h (List.mem_filter.mp m).1,(wiresND p.valid.fr).filter _⟩
  intro x a
  rcases List.mem_cons.mp a with rfl|k
  · exact ⟨List.mem_cons_self,by simp [localTo]⟩
  have u := Bool.and_eq_true_iff.mp (List.mem_filter.mp k).2
  have m := List.contains_iff_mem.mp u.1
  have n : nib i x ≠ 0 := by
    intro l
    have z := MC.Cut.extract i s x 0 (l.trans (nib0 i).symm)
    exact (bne_iff_ne.mp u.2) (by simpa using z)
  exact ⟨List.mem_cons_of_mem _ m,(stageInfo p.valid.fr).2.2.1 _ m i s n⟩

theorem translateND {I : Word} (h : I.Nodup) (x : Mask) :
    (I.map (fun y => y ^^^ x)).Nodup := by
  induction I with
  | nil => simp
  | cons a I ih =>
    obtain ⟨t,k⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih k⟩
    intro v
    obtain ⟨b,m,e⟩ := List.mem_map.mp v
    exact t ((show b = a by bv_decide) ▸ m)

theorem pureThreshold (p : Least F) (s : i ∈ positions) (a : localTo i x)
    (m : x ∈ wires F) (n : x ∉ stage F) : paid F i ≤ 3 := by
  let D := localPool F i
  obtain ⟨nd,h⟩ := poolOK p s
  have z : x ≠ 0 := fun e => MC.Ports.notZero (asRun p.valid.ok) p.valid.fr
    (leastBoth ⟨p.valid.ok,p.shortest⟩) (e ▸ m)
  have q : (D ++ D.map (fun y => y ^^^ x)).Nodup := by
    refine List.nodup_append.mpr ⟨nd,translateND nd _,?_⟩
    intro y t v u e
    obtain ⟨j,r,f⟩ := List.mem_map.mp u
    have b : y ^^^ j = x := by bv_decide
    rcases List.mem_cons.mp (h y t).1 with k|k
    · have l : j = x := by bv_decide
      exact n (l ▸ (List.mem_cons.mp (h j r).1).resolve_left (by intro b;apply z;exact l.symm.trans b))
    rcases List.mem_cons.mp (h j r).1 with l|l
    · exact n ((show y = x by bv_decide) ▸ k)
    apply n;rw [←b]
    exact stagePair p k l (by rw [b];exact singleOK (laneOf s a)) (b.symm ▸ m)
  let U : List Nib := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  have all : ∀ j : Nib, j ∈ U := by unfold U;native_decide
  have bound (y) (v : localTo i y) : y ∈ U.map (Replay.spread i) :=
    List.mem_map.mpr ⟨_,all _,Replay.spreadEq s v⟩
  have b := subLen (ys:=U.map (Replay.spread i)) q (by
    intro y g
    apply bound
    rcases List.mem_append.mp g with r|r
    · exact (h y r).2
    obtain ⟨j,fj,rfl⟩ := List.mem_map.mp r
    have := (h j fj).2
    unfold localTo at *;bv_decide)
  change (localPool F i ++ (localPool F i).map _).length ≤ _ at b
  rw [List.length_append,List.length_map,List.length_map,poolCount p.valid s,
    show U.length = 16 by rfl] at b
  omega

theorem stageAtFour (p : Least F) (s : i ∈ positions) (q : 4 ≤ paid F i)
    (a : localTo i x) (m : x ∈ wires F) : x ∈ stage F :=
  Classical.byContradiction (fun n => by have := pureThreshold p s a m n;omega)
#print axioms stageAtFour
end
end MC.Cut.Strip.Fold.Triad.Core
