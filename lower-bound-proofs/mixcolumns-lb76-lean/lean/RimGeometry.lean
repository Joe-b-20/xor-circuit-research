import RimCost
namespace MC.Rim
open MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3500000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h x : Mask} {L W : Word}

theorem noSeven {Q : Word} (wf : wellFormed gs) (fr : Fresh gs) (s : ∀ x ∈ helpers t gs, degree t gs x ≤ 6)
    (sub : Q ⊆ absent t gs) (d : Q.Nodup) (six : 7 ≤ Q.length) :
    2*(Q.length-4) ≤ (holes t gs Q).length := by
  have no : ¬ Five.Clique t gs Q := by
    intro k
    obtain ⟨h,m,p⟩ := Five.five_block wf fr sub d k (by omega)
    have l : Q ⊆ missLinks t gs h := fun _ i => linkMem.mpr ⟨sub i,p _ i⟩
    have := subLen d l
    have := s _ m
    unfold degree uCount at this
    omega
  obtain ⟨L,n,i,u⟩ := Five.deficits wf fr sub d no
  exact Nat.le_trans u (subLen n (fun _ j => (holeMem d).mpr (i _ j)))

theorem missing (ok : Run t gs) (fr : Fresh gs) (q : 8 ≤ (absent t gs).length)
    (s : ∀ x ∈ helpers t gs, degree t gs x ≤ 6) (c : vacancies t gs ≤ 10)
    (mx : x ∈ absent t gs) (w : W.Nodup) (sub : W ⊆ absent t gs) (o : x ∉ W)
    (no : ∀ y ∈ W, ¬ Five.Link t gs x y) :
    W.length ≤ 2 := by
  unfold vacancies at c
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have l := remove d mx w sub o no
  have m := List.length_erase_of_mem mx
  have p := noSeven ok.1 fr s (Q:=(absent t gs).erase x) (fun _ i => List.mem_of_mem_erase i)
    (d.erase x) (by omega)
  omega


theorem meetsThree (fr : Fresh gs) (q : 8 ≤ (absent t gs).length)
    (c : vacancies t gs ≤ 10) (u : uCount t gs h = 4) :
    ∃ x ∈ outside t gs h, 3 ≤ (meetings t gs h x).length := by
  apply Classical.byContradiction
  intro no
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have low : ∀ x ∈ outside t gs h, 2 ≤ (misses t gs (missLinks t gs h) x).length := by
    intro x m
    have : (meetings t gs h x).length < 3 := Nat.lt_of_not_ge (fun z => no ⟨x,m,z⟩)
    have := meetSize t gs h x
    omega
  have o := outsideSize t gs h
  have p : 2 * (2*(outside t gs h).length) ≤ vacancies t gs := by
    have a := (minimumSum (f:=fun x => (misses t gs (missLinks t gs h) x).length) low).1
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) (block d (d.filter _)
      (fun _ i => (linkMem.mp i).1) (d.filter _) (fun _ i => (ext i).1)
      (fun _ i j => (ext i).2 (linkMem.mp j).2))
  omega

theorem fourGap (ok : Run t gs) (fr : Fresh gs) (q : 8 ≤ (absent t gs).length)
    (s : ∀ x ∈ helpers t gs, degree t gs x ≤ 6) (c₀ : vacancies t gs ≤ 10)
    (sp : Split t gs h L) (u : uCount t gs h = 4) (r : slack t gs = 2) : False := by
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have w : (missLinks t gs h).Nodup := d.filter _
  have o := outsideSize t gs h
  have enough (x) (m : x ∈ outside t gs h) : 2 ≤ (meetings t gs h x).length := by
    have k := missing ok fr q s c₀ (ext m).1 (W:=misses t gs (missLinks t gs h) x) (w.filter _)
      (fun _ i => (linkMem.mp (List.mem_filter.mp i).1).1)
      (fun i => (ext m).2 (linkMem.mp (List.mem_filter.mp i).1).2)
      (fun _ i => by have := (List.mem_filter.mp i).2;simpa using this)
    have := meetSize t gs h x
    omega
  obtain ⟨x,mx,a⟩ := meetsThree fr q c₀ u
  let c := ink t (h ^^^ x) ^^^ paint t gs x
  have all : missLinks t gs h ⊆ classOf t gs h L c := by
    intro y my
    have link : ∃ z ∈ outside t gs h, Five.Link t gs y z := by
      apply Classical.byContradiction
      intro no
      have k := missing ok fr q s c₀ (linkMem.mp my).1 (W:=outside t gs h) (d.filter _)
        (fun _ i => (ext i).1) (fun i => (ext i).2 (linkMem.mp my).2)
        (fun z i l => no ⟨z,i,l⟩)
      omega
    obtain ⟨z,mz,l⟩ := link
    have j : y ∈ meetings t gs h z := List.mem_filter.mpr ⟨my,decide_eq_true l.sym⟩
    have sub (v) : meetings t gs h v ⊆ missLinks t gs h := fun _ i => (List.mem_filter.mp i).1
    have k := enough z mz
    obtain ⟨e,p,v⟩ := intersect (A:=meetings t gs h z) (B:=meetings t gs h x) (w.filter _) (w.filter _) (sub z) (sub x)
      (by unfold uCount at u;omega)
    have f := sp.see z (ext mz).1 (ext mz).2
    exact overlap (f p) (sp.see x (ext mx).1 (ext mx).2 v) (f j)
  have a := subLen w all
  have k := sp.bound c
  unfold uCount at u
  omega
end
#print axioms MC.Rim.fourGap
end MC.Rim
