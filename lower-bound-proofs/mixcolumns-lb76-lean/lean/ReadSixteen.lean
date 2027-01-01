import ReadPush
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

private theorem contributePast (L : List (Nib × Mask)) (v : Nib) :
    contribute L v = contribute (pastRows L) v := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [stepContribution,ih]
    by_cases m : a.2 ∈ primary (col 2)
    · have t : touching1or2 a := List.all_eq_true.mp
        (show (primary (col 2)).all fun x => x &&& in12 != 0 by native_decide) _ m
      have e : pastRows (a::L) = a::pastRows L := by
        unfold pastRows;rw [List.filter_cons,if_pos t,List.filter_cons,if_pos (List.contains_iff_mem.mpr m)]
      rw [e,stepContribution]
    have e : pastRows (a::L) = pastRows L := by
      unfold pastRows;rw [List.filter_cons];split <;> simp [m]
    rw [e,if_pos (.inr m),Exterior.zeros]

private theorem singleContribute {s : Nib} (m : x ∈ primary (col 2))
    (eq : pastRows L = [(s,x)]) (v : Nib) :
    contribute L v = (if codeBit x &&& v = 0 then 0 else s) := by
  rw [contributePast,eq,stepContribution,zeroContribution [] rfl v,Exterior.zerosR]
  simp [m]

private theorem feedbackOff {s : Nib} (e : Exterior.early F L)
    (m : x ∈ primary (col 2)) (k : (s,x) ∈ L) :
    Exterior.single (codeBit x) ∧ s &&& codeBit x = 0 := by
  obtain ⟨a,b,c,d⟩ := e _ k
  have v : codeBit (row 2) = 1 ∧ codeBit (row 10) = 2 ∧
      codeBit (row 18) = 4 ∧ codeBit (row 26) = 8 := by native_decide
  change x ∈ [row 2,row 10,row 18,row 26] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · rw [v.1]
    exact ⟨.inl rfl,Classical.byContradiction (fun n => Nat.lt_irrefl _ (a n))⟩
  · rw [v.2.1]
    exact ⟨.inr (.inl rfl),Classical.byContradiction (fun n => Nat.lt_irrefl _ (b n))⟩
  · rw [v.2.2.1]
    exact ⟨.inr (.inr (.inl rfl)),Classical.byContradiction (fun n => Nat.lt_irrefl _ (c n))⟩
  rw [v.2.2.2]
  exact ⟨.inr (.inr (.inr rfl)),Classical.byContradiction (fun n => Nat.lt_irrefl _ (d n))⟩

theorem oneExtraExpanded (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) (e : Exterior.early F L)
    (k : L.map Prod.fst ⊆ U)
    (cap : (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16) :
    ∃ T, Exterior.early F T ∧ T.map Prod.fst ⊆ U ∧
      (∀ i, reads (atBit T i) = reads (atBit L i)) ∧
      (readMisses T U).length + (pastRows T).length ≤ 1 := by
  obtain ⟨g,m,_⟩ := List.mem_map.mp (out (show row 2 ∈ primary (col 2) by decide))
  have lo := Exterior.fifteen p.ok (columnTwoRank p m List.mem_cons_self)
  obtain ⟨T,V,early,sub,q,s,y,n⟩ := expandedReads p sp out eq e k
  have vz : V.length = 0 := by
    by_cases a : (F.filter Seventh.incoming).length = 15
    · exact n a (by omega)
    omega
  rw [List.length_eq_zero_iff.mp vz,List.nil_append] at s sub
  exact ⟨T,early,sub,q,by rw [List.length_nil] at s;omega⟩

theorem oneExtraOf (proof : ∃ T, Exterior.early F T ∧ T.map Prod.fst ⊆ U ∧
      (∀ i, reads (atBit T i) = reads (atBit L i)) ∧
      (readMisses T U).length + (pastRows T).length ≤ 1) :
    (axes8.filter fun i => !U.contains (reads (atBit L i))).length ≤ 1 ∨
     ∃ (u s : Nib), Exterior.single u ∧ s ∈ U ∧ s &&& u = 0 ∧
       ∀ i ∈ axes8, (reads (atBit L i) ^^^ (if u &&& columnSig i = 0 then 0 else s)) ∈ U := by
  obtain ⟨T,early,sub,q,price⟩ := proof
  by_cases z : (pastRows T).length = 0
  · left
    have h : (readMisses T U).length ≤ 1 := by omega
    simpa only [readMisses,directSig,zeroContribution _ z,q,Exterior.zerosR] using h
  right
  have y : (pastRows T).length = 1 := by omega
  obtain ⟨⟨s,x⟩,j⟩ := List.length_eq_one_iff.mp y
  have m : (s,x) ∈ pastRows T := by rw [j];simp
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have u : (s,x) ∈ T := (List.mem_filter.mp a).1
  have v : x ∈ primary (col 2) := List.contains_iff_mem.mp b
  obtain ⟨f,d⟩ := feedbackOff early v u
  have h : s ∈ U := sub (List.mem_map_of_mem u)
  refine ⟨codeBit x,s,f,h,d,?_⟩
  intro i mi
  have r : directSig T i ∈ U := by
    apply Classical.byContradiction;intro no
    have w : i ∈ readMisses T U := List.mem_filter.mpr ⟨mi,by simp [no]⟩
    have := List.length_pos_of_mem w
    omega
  rwa [directSig,q,singleContribute v j] at r

/-- With one unit of slack exactly two possibilities remain. At most one
read is absent, or one earlier row supplies a common correction. That row
cannot depend on itself. -/
theorem oneExtraRead (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) (e : Exterior.early F L)
    (k : L.map Prod.fst ⊆ U)
    (cap : (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16) :
    (axes8.filter fun i => !U.contains (reads (atBit L i))).length ≤ 1 ∨
     ∃ (u s : Nib), Exterior.single u ∧ s ∈ U ∧ s &&& u = 0 ∧
       ∀ i ∈ axes8, (reads (atBit L i) ^^^ (if u &&& columnSig i = 0 then 0 else s)) ∈ U := by
  exact oneExtraOf (oneExtraExpanded p sp out eq e k cap)

#print axioms oneExtraRead
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
