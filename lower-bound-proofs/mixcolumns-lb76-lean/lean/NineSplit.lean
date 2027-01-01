import NineGraph
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 5800000
noncomputable section
open Classical
variable {gs : List Gate} {h : Mask} {L : Word}

theorem surplus {U : Word} {f : Mask → Nat} {p : Mask → Bool}
    (b : ∀ x ∈ U, 1 ≤ f x ∧ (p x = true → 3 ≤ f x)) :
    U.length + 2*(U.filter p).length ≤ (U.map f).sum := by
  induction U with
  | nil => simp
  | cons x U ih =>
    have := b x List.mem_cons_self
    have := ih (fun y i => b y (List.mem_cons_of_mem _ i))
    rw [List.filter_cons,List.map_cons,List.sum_cons,List.length_cons]
    split
    · next e => have := (b x List.mem_cons_self).2 e;rw [List.length_cons];omega
    omega

theorem four9 (c : Nine gs) (g : Graph gs) (m : h ∈ helpers false gs)
    (sp : Split false gs h L) (u : uCount false gs h = 4) (s : S gs = 2) : False := by
  let O := outside false gs h
  let W := missLinks false gs h
  let f := fun x => (misses false gs W x).length
  have b : 2*(O.map f).sum ≤ vacancies false gs := cross c.fr h
  have p := g.room
  have := g.loss
  have v : vacancies false gs ≤ 14 := by omega
  have o : O.length = 5 := by
    have z : uCount false gs h + O.length = 9 := (outsideSize _ _ _).trans c.q
    omega
  have low (x) (i : x ∈ O) : 1 ≤ f x := by
    have := noFour c.ok c.fr m i
    have := meetSize false gs h x
    unfold f W;omega
  have some3 : ∃ x ∈ O, 3 ≤ (meetings false gs h x).length := by
    apply Classical.byContradiction
    intro no
    have k := (minimumSum (U:=O) (f:=f) (k:=2) (by
      intro x i
      have : (meetings false gs h x).length < 3 := Nat.lt_of_not_ge (fun a => no ⟨x,i,a⟩)
      have := meetSize false gs h x
      unfold f W;omega)).1
    omega
  obtain ⟨x,mx,a⟩ := some3
  have nd : (absent false gs).Nodup := (evenND c.fr).filter _
  have d : W.Nodup := nd.filter _
  let col := ink false (h ^^^ x) ^^^ paint false gs x
  have all : W ⊆ classOf false gs h L col := by
    intro y my
    let l := fun z => decide (Five.Link false gs y z)
    have big : 2 ≤ (O.filter l).length := by
      have t := vertex9 c g.deg (linkMem.mp my).1 (W:=O.filter fun z => !l z)
        ((nd.filter _).filter _) (fun _ i => (ext (List.mem_filter.mp i).1).1)
        (fun i => (ext (List.mem_filter.mp i).1).2 (linkMem.mp my).2)
        (fun _ i => by simpa [l] using (List.mem_filter.mp i).2)
      have := Five.splitLength O l
      omega
    have find : ∃ z ∈ O, l z = true ∧ 2 ≤ (meetings false gs h z).length := by
      apply Classical.byContradiction
      intro no
      have := surplus (U:=O) (f:=f) (p:=l) (by
        intro z i
        refine ⟨low _ i,?_⟩
        intro j
        have : (meetings false gs h z).length < 2 := Nat.lt_of_not_ge (fun r => no ⟨z,i,j,r⟩)
        have := meetSize false gs h z
        unfold f W;omega)
      omega
    obtain ⟨z,mz,k,w⟩ := find
    have j : y ∈ meetings false gs h z :=
      List.mem_filter.mpr ⟨my,decide_eq_true (of_decide_eq_true k : Five.Link false gs y z).sym⟩
    have sub (v) : meetings false gs h v ⊆ W := fun _ i => (List.mem_filter.mp i).1
    obtain ⟨e,r,t⟩ := intersect (A:=meetings false gs h z) (B:=meetings false gs h x)
      (d.filter _) (d.filter _) (sub z) (sub x) (by change W.length = 4 at u;omega)
    have i := sp.see z (ext mz).1 (ext mz).2
    exact overlap (i r) (sp.see x (ext mx).1 (ext mx).2 t) (i j)
  have := subLen d all
  have := sp.bound col
  change W.length = 4 at u
  unfold S at s
  omega

theorem dark9 (c : Nine gs) (g : Graph gs) (m : h ∈ helpers false gs)
    (z : rCount false gs h = 0) :
    uCount false gs h ≤ 4 ∧ (S gs ≤ 2 → uCount false gs h ≤ 3) ∧ S gs ≠ 0 := by
  obtain ⟨L,sp⟩ := splitFloor c.ok c.fr m c.low z
  have o : uCount false gs h + (outside false gs h).length = 9 :=
    (outsideSize _ _ _).trans c.q
  have v := g.room
  have := g.loss
  have := g.missing
  have d := g.deg h m
  have k := c.low h m
  unfold degree at d k
  have w := (account9 c).1
  have cross (k : Nat) : (k : Int) + S gs + 1 ≤ uCount false gs h →
      2*(k*(outside false gs h).length) ≤ vacancies false gs := countCross c.fr sp
  have a := cross 2
  have b := cross 3
  have i := cross 4
  have j := cross 5
  by_cases l : 2 ≤ S gs
  · have t := maxBlock c g m (by omega)
    have e : S gs = 2 → uCount false gs h ≠ 4 := fun f u => four9 c g m sp u f
    omega
  have r : uCount false gs h = 3 ∨ uCount false gs h = 4 ∨ uCount false gs h = 5 ∨
      uCount false gs h = 6 ∨ uCount false gs h = 7 := by omega
  rcases r with e|e|e|e|e <;> omega
end
#print axioms MC.Rim.dark9
end MC.Rim
