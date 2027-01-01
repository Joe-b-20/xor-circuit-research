import Credits
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 3500000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h x : Mask} {L W : Word}

theorem vertex (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs)
    (mx : x ∈ absent t gs) (w : W.Nodup) (sub : W ⊆ absent t gs) (o : x ∉ W)
    (no : ∀ y ∈ W, ¬ Five.Link t gs x y) :
    (W.length : Int) + slack t gs ≤ 3 := by
  have c := (allowance ok fr b s).2.2
  unfold vacancies at c
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have l := remove d mx w sub o no
  have m := List.length_erase_of_mem mx
  have q : 7 ≤ (absent t gs).length := by rw [b.2.1];cases t <;> decide
  have p := atSix ok.1 fr s (Q:=(absent t gs).erase x) (fun _ i => List.mem_of_mem_erase i)
    (d.erase x) (by omega)
  omega

def outside (t : Bool) (gs : List Gate) (h : Mask) :=
  (absent t gs).filter fun e => !decide (Touch gs (core t) h e)

theorem outsideSize (t : Bool) (gs : List Gate) (h : Mask) :
    uCount t gs h + (outside t gs h).length = (absent t gs).length :=
  Five.splitLength _ (fun e => decide (Touch gs (core t) h e))

theorem ext {e : Mask} (m : e ∈ outside t gs h) :
    e ∈ absent t gs ∧ ¬ Touch gs (core t) h e := by simpa [outside] using m

theorem meetSize (t : Bool) (gs : List Gate) (h x : Mask) :
    (meetings t gs h x).length + (misses t gs (missLinks t gs h) x).length = uCount t gs h :=
  Five.splitLength _ (fun e => decide (Five.Link t gs x e))

theorem upperMeet (fr : Fresh gs) (sp : Split t gs h L) (m : x ∈ outside t gs h) :
    ((meetings t gs h x).length : Int) ≤ slack t gs + 1 := by
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have u := subLen (xs:=meetings t gs h x) ((d.filter _).filter _) (sp.see x (ext m).1 (ext m).2)
  have v := sp.bound (ink t (h ^^^ x) ^^^ paint t gs x)
  omega

theorem countCross (fr : Fresh gs) (sp : Split t gs h L) {k : Nat}
    (min : (k : Int) + slack t gs + 1 ≤ uCount t gs h) :
    2 * (k*(outside t gs h).length) ≤ vacancies t gs := by
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have low : ∀ x ∈ outside t gs h, k ≤ (misses t gs (missLinks t gs h) x).length := by
    intro x m
    have := upperMeet fr sp m
    have := meetSize t gs h x
    omega
  have a := (minimumSum (f:=fun x => (misses t gs (missLinks t gs h) x).length) low).1
  exact Nat.le_trans (Nat.mul_le_mul_left _ a) (block d (d.filter _)
    (fun _ i => (linkMem.mp i).1) (d.filter _) (fun _ i => (ext i).1)
    (fun _ i j => (ext i).2 (linkMem.mp j).2))

theorem intersect {A B : Word} (d : A.Nodup) (n : B.Nodup) (a : A ⊆ W) (b : B ⊆ W)
    (size : W.length < A.length+B.length) : ∃ e ∈ A, e ∈ B := by
  apply Classical.byContradiction
  intro no
  have m : (A ++ B).Nodup := List.nodup_append.mpr ⟨d,n,by
    intro x i y j eq;subst y;exact no ⟨_,i,j⟩⟩
  have := subLen m (ys:=W) fun _ i => (List.mem_append.mp i).elim (fun j => a j) (fun j => b j)
  rw [List.length_append] at this
  omega

theorem fourImpossible (ok : Run t gs) (fr : Fresh gs) (b : Branch t gs) (s : Strict t gs)
    (sp : Split t gs h L) (u : uCount t gs h = 4) (r : slack t gs = 2) : False := by
  have d : (absent t gs).Nodup := (evenND fr).filter _
  have w : (missLinks t gs h).Nodup := d.filter _
  have q : 7 ≤ (absent t gs).length := by rw [b.2.1];cases t <;> decide
  have o := outsideSize t gs h
  have enough (x) (m : x ∈ outside t gs h) : 3 ≤ (meetings t gs h x).length := by
    have k := vertex ok fr b s (ext m).1 (W:=misses t gs (missLinks t gs h) x) (w.filter _)
      (fun _ i => (linkMem.mp (List.mem_filter.mp i).1).1)
      (fun i => (ext m).2 (linkMem.mp (List.mem_filter.mp i).1).2)
      (fun _ i => by have := (List.mem_filter.mp i).2;simpa using this)
    have := meetSize t gs h x
    omega
  obtain ⟨x,mx⟩ := List.exists_mem_of_length_pos (show 0 < (outside t gs h).length by omega)
  let c := ink t (h ^^^ x) ^^^ paint t gs x
  have all : missLinks t gs h ⊆ classOf t gs h L c := by
    intro y my
    have link : ∃ z ∈ outside t gs h, Five.Link t gs y z := by
      apply Classical.byContradiction
      intro no
      have k := vertex ok fr b s (linkMem.mp my).1 (W:=outside t gs h) (d.filter _)
        (fun _ i => (ext i).1) (fun i => (ext i).2 (linkMem.mp my).2)
        (fun z i l => no ⟨z,i,l⟩)
      omega
    obtain ⟨z,mz,l⟩ := link
    have j : y ∈ meetings t gs h z := List.mem_filter.mpr ⟨my,decide_eq_true l.sym⟩
    have sub (v) : meetings t gs h v ⊆ missLinks t gs h := fun _ i => (List.mem_filter.mp i).1
    have a := enough x mx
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
end MC.Dense
