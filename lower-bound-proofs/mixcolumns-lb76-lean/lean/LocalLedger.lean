import JointBoth

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes TwoHoles
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F G : List Gate} {g : Gate} {x : Mask}
variable {T B : List (Nib × Mask)} {U : List Nib}

/-- A step that introduces a low coordinate at an active key. -/
def lowStep (g : Gate) := Seventh.incoming g && (edge g &&& in12 != 0)

private def coldCount (T : List (Nib × Mask)) :=
  (T.filter fun a => !touching1or2 a).length

private theorem coldTotal (T : List (Nib × Mask)) :
    coldCount T + (T.filter touching1or2).length = T.length := by
  unfold coldCount
  induction T with
  | nil => rfl
  | cons a T ih =>
    cases h : touching1or2 a <;> simp [h] <;> omega

private theorem coldRest (j : x &&& in12 ≠ 0) (T : List (Nib × Mask)) :
    coldCount (rest x T) = coldCount T := by
  unfold coldCount rest
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases h : a.2 = x
  · simp [touching1or2,h]; exact j
  simp [h]

private theorem coldPull (j : val g &&& in12 ≠ 0) (T : List (Nib × Mask)) :
    coldCount T ≤ coldCount (pull g T) := by
  have h := coldRest j T
  unfold coldCount at *
  rw [pull,List.filter_cons,List.filter_cons]
  split <;> split <;> first | omega | simp only [List.length_cons] <;> omega

private theorem coldEnter (g : Gate) (T B : List (Nib × Mask)) :
    coldCount T + (if allExt g then 1 else 0) ≤
      coldCount (joinQ g T B) + (if lowStep g then 1 else 0) := by
  by_cases h : allExt g
  · have k := (Bool.and_eq_true_iff.mp h).1
    by_cases v : edge g &&& in12 = 0
    · simp [joinQ,h,coldCount,touching1or2,v,lowStep]
    have j := bne_iff_ne.mpr v
    simp only [joinQ,h,if_true,coldCount,List.filter_cons,touching1or2,j,lowStep,k]
    simp
  simp [joinQ,h]

private def lowFunds (F : List Gate) :=
  (F.filter lowStep).length + (F.filter aux2).length + (F.filter rowFee).length

private theorem lowMore (g : Gate) (F : List Gate) :
    lowFunds F + (if lowStep g then 1 else 0) ≤ lowFunds (g::F) ∧
    (rowFee g ∨ aux2 g → lowFunds F + 1 ≤ lowFunds (g::F)) := by
  unfold lowFunds
  rw [List.filter_cons,List.filter_cons,List.filter_cons]
  cases lowStep g <;> cases aux2 g <;> cases rowFee g <;> simp <;> omega

/-- Run the signature argument on any subprogram containing the four low
outputs. Requests with no low component survive to the end without supplying
a signature. Deducting them removes the charge for every high-only entry. -/
private theorem localLedger (z : stable G) (sub : F.Sublist G)
    (wf : wellFormed F) (fr : Fresh F) (a : Work G F T B U) :
    16 + coldCount T + 2*(exits2 F).length ≤ U.length + T.length +
      (B.length + 2*(exits2 F).length - 3) + lowFunds F := by
  induction F generalizing T B U with
  | nil =>
    have y : ∀ t ∈ T, t.2 ∈ inputs ∨ t.2 &&& in12 = 0 := by
      intro t m
      simpa only [wires,List.map_nil,List.nil_append] using (a.ready _ m).2
    have e := endForest (F:=G) (W:=B) (T:=T) a.supp a.bal z a.align a.q y
    have := coldTotal T
    rw [show (exits2 []).length = 0 by rfl]
    omega
  | cons g F ih =>
    have sub' : F.Sublist G := ((List.Sublist.refl F).cons g).trans sub
    have f := (wf_cons.mp wf).2
    have r : Fresh F := fr.2
    obtain ⟨b,b'⟩ := lowMore g F
    by_cases j : Seventh.incoming g
    · have off : ¬rowFee g := fun h => by
        have q := (rowHot h).1
        simp [Seventh.incoming,q] at j
      obtain ⟨V,w,l⟩ := takeEntry sub' wf (sub.subset List.mem_cons_self) j a
      have := ih sub' f r w
      have := coldEnter g T B
      rw [exitNil (.inl off)]
      omega
    by_cases use : val g ∈ T.map Prod.snd ∧ quiet (val g) ∧ val g &&& in12 ≠ 0
    · obtain ⟨m,q,n⟩ := use
      have d := b' (feeHit q n)
      have k : key g.1 = key g.2 := by
        rw [keyZero,val,keyAdd] at q;bv_decide
      by_cases x : quiet g.1
      · have y : quiet g.2 := (keyZero _).mpr (k ▸ (keyZero _).mp x)
        obtain ⟨V,w,l⟩ := takePull wf fr j m x y a
        have := ih sub' f r w
        have := coldPull n T
        rw [exitNil (.inr x)]
        omega
      have y : ¬quiet g.2 := fun v => x ((keyZero _).mpr (k.trans ((keyZero _).mp v)))
      obtain ⟨V,w,l⟩ := takeLift sub' wf fr j m x y k a
      have h := ih sub' f r w
      rw [show (liftW g T B).length = B.length + 2 by rfl,coldRest n T] at h
      have casesE : (exits2 (g::F)).length = (exits2 F).length ∨
          (exits2 (g::F)).length = (exits2 F).length + 1 := by
        unfold exits2;rw [List.filter_cons];split <;> simp
      rcases casesE with v|v <;> omega
    have off : ¬rowFee g := by
      intro h
      exact use ⟨a.pend _ (List.contains_iff_mem.mp h) List.mem_cons_self,rowHot h⟩
    have v : val g ∉ T.map Prod.snd ∨ ¬quiet (val g) ∨ val g &&& in12 = 0 := by
      by_cases o : val g ∈ T.map Prod.snd
      · right;by_cases t : quiet (val g)
        · exact .inr (Classical.byContradiction fun e => use ⟨o,t,e⟩)
        exact .inl t
      exact .inl o
    have := ih sub' f r (takeSkip j v a)
    rw [exitNil (.inl off)]
    omega

theorem elevenLocal (z : stable G) (wf : wellFormed G) (fr : Fresh G)
    (out : primary (col 2) ⊆ wires G) (n : 2 ≤ (exits2 G).length) :
    11 ≤ (G.filter lowStep).length + (G.filter aux2).length := by
  have ready : readyQ G startQ := by
    intro a m
    have k : a.2 ∈ primary (col 2) :=
      (show startQ.map Prod.snd ⊆ primary (col 2) by decide) (List.mem_map_of_mem m)
    have q : (primary (col 2)).all Triple.quiet := by native_decide
    exact ⟨List.all_eq_true.mp q _ k,.inl (out k)⟩
  have w : Work G G startQ [] [] := by
    refine ⟨pendingStart _,ready,fun _ m => (List.not_mem_nil m).elim,fun _ => rfl,rfl,
      spanStart _,spanStart7 _,startAlign,?_,fun _ m => (List.not_mem_nil m).elim⟩
    intro a m
    simp only [startQ,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl <;> left <;> decide
  have a := localLedger z (List.Sublist.refl _) wf fr w
  simp only [List.length_nil,show startQ.length = 4 by rfl,lowFunds] at a
  have nd : ((G.filter rowFee).map val).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map val) (List.nodup_append.mp (wiresND fr)).1
  have sub : (G.filter rowFee).map val ⊆ primary (col 2) := by
    intro x m
    obtain ⟨g,q,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp q).2
  have b := Sharing.length_le nd (fun _ m => sub m)
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at b
  omega

end MC.Cut.Strip.Fold.Triad.Exterior
