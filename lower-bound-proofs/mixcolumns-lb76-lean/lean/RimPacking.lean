import RimRates
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 4200000
noncomputable section
open Classical
variable {gs : List Gate} {U : Word} {h j : Mask}

theorem trim (c : Case gs) (m : h ∈ helpers false gs) (n : j ∈ helpers false gs)
    (ne : h ≠ j) (d : U.Nodup) (s : U ⊆ missLinks false gs h) :
    ∃ V : Word, V.Nodup ∧ V ⊆ U ∧ (∀ x ∈ V, x ∉ missLinks false gs j) ∧ U.length ≤ V.length+1 := by
  let f := fun x => decide (x ∈ missLinks false gs j)
  have k : (U.filter f).length ≤ 1 := by
    have e := d.filter f
    have i (x) (a : x ∈ U.filter f) : Touch gs (core false) h x ∧ Touch gs (core false) j x :=
      ⟨(linkMem.mp (s (List.mem_filter.mp a).1)).2,
       (linkMem.mp (of_decide_eq_true (List.mem_filter.mp a).2 : x ∈ missLinks false gs j)).2⟩
    generalize U.filter f = Q at i e ⊢
    match Q with
    | [] | [_] => simp
    | x::y::_ =>
      obtain ⟨a,b⟩ := i x (by simp)
      obtain ⟨u,v⟩ := i y (by simp)
      have t := oneCommon c.ok.1 c.fr (helperOk m).1 (helperOk n).1 ne (helperOk m).2 a u b v
      exact False.elim ((List.nodup_cons.mp e).1 (by simp [t]))
  have l := Five.splitLength U f
  exact ⟨_,d.filter (fun x => !f x),fun _ i => (List.mem_filter.mp i).1,
    fun _ i => by simpa [f] using (List.mem_filter.mp i).2,by omega⟩

def quads (gs : List Gate) (H : Word) := H.filter fun x =>
  decide (rCount false gs x = 0 ∧ uCount false gs x = 4)

theorem countQuads (c : Case gs) (q : num gs = 8) :
    (quads gs (helpers false gs)).length ≤ 2 := by
  have d : (quads gs (helpers false gs)).Nodup := ((ndOdd c.fr).filter _).filter _
  have i (x) (m : x ∈ quads gs (helpers false gs)) :
      x ∈ helpers false gs ∧ (missLinks false gs x).length = 4 :=
    ⟨(List.mem_filter.mp m).1,(of_decide_eq_true (List.mem_filter.mp m).2).2⟩
  generalize quads gs (helpers false gs) = Q at d i ⊢
  match Q with
  | [] | [_] | [_,_] => simp
  | x::y::z::_ =>
    obtain ⟨a,b⟩ := i x (by simp)
    obtain ⟨u,v⟩ := i y (by simp)
    obtain ⟨p,w⟩ := i z (by simp)
    have nd (x) : (missLinks false gs x).Nodup := ((evenND c.fr).filter _).filter _
    obtain ⟨Y,dy,sy,ny,ly⟩ := trim c u a (by simp at d;grind) (nd y) (List.Subset.refl _)
    obtain ⟨T,dt,st,nt,lt⟩ := trim c p a (by simp at d;grind) (nd z) (List.Subset.refl _)
    obtain ⟨Z,dz,sz,nz,lz⟩ := trim c p u (by simp at d;grind) dt st
    have r : (missLinks false gs x ++ (Y ++ Z)).Nodup := by
      refine List.nodup_append.mpr ⟨nd x,List.nodup_append.mpr ⟨dy,dz,?_⟩,?_⟩
      · intro i mi j mj e;subst j;exact nz i mj (sy mi)
      intro i mi j mj e;subst j
      exact (List.mem_append.mp mj).elim (fun l => ny i l mi) (fun l => nt i (sz l) mi)
    have s : missLinks false gs x ++ (Y ++ Z) ⊆ absent false gs := by
      intro i mi
      rcases List.mem_append.mp mi with j|j
      · exact (linkMem.mp j).1
      exact (List.mem_append.mp j).elim (fun t => (linkMem.mp (sy t)).1)
        (fun t => (linkMem.mp (st (sz t))).1)
    have t := subLen r s
    simp only [List.length_append] at t
    unfold num at q
    omega
end
#print axioms MC.Rim.countQuads
end MC.Rim
