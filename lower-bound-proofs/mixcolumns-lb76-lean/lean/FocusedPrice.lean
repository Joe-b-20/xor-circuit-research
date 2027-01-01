import Focused77
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
open Triple (act)
open Physical
noncomputable section
variable {K : Mask} {c : Mask → Bool}

private theorem activeFilter (L : List Gate) :
    (L.filter charged).filter (fun g => act (val g)) = L.filter Triple.live := by
  induction L with
  | nil => rfl
  | cons g L ih =>
    have n : act (val g) → quiet (val g) = false := fun e => by simp [quiet,e]
    simp only [List.filter_cons]
    split
    · rw [List.filter_cons,ih]
      simp only [charged,incoming,Triple.live,Triple.feed] at *
      grind
    rw [ih]
    simp only [charged,incoming,Triple.live,Triple.feed] at *
    grind

/-- Both low and total gate counts are measured on the same restored list. -/
theorem simultaneousSlack (p : Valid F) (b : Character c) (h : focus F K) (n : K ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (e : key x = K) (q : key y = K) (ne : x ≠ y)
    (save : ((outputs.filter fun x => !quiet x).filter c).length + 2 ≤
      ((keyReads F K).filter c).length) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length + 3 + effective F ≤
      (F.filter Triple.live).length + (F.filter richGate).length + over F ∧
      (G.filter charged).length + 3 ≤ (F.filter charged).length := by
  have m : x ∈ wires F :=
    (List.Sublist.append ((List.filter_sublist).map val) List.filter_sublist).subset mx
  obtain ⟨L,w,u,r,l⟩ := projectKey p b h m e n
  obtain ⟨G,v,t⟩ := restoreKeyList (f:=tilt K c) p w u (fun x m a =>
    ⟨r _ (p.ok.2 _ m) a,tiltPair _ _ _⟩)
  have hi := reserveHighSlack b r
  have s := (List.filter_append_perm (fun g : Gate => act (val g)) L).length_eq
  rw [List.length_append] at s
  have := countUsed F K c
  have := countFixes outputs K c n
  have := twoK mx my e q ne
  unfold bitCost at l
  rw [countPorts] at save
  let H := (outputs.filter (fixes K c)).map (fun x => ((tilt K c x,K) : Gate))
  have sub : (G.filter charged).Sublist (H ++ L) := t.trans List.filter_sublist
  have a := sub.length_le
  have d := (sub.filter (fun g => act (val g))).length_le
  rw [activeFilter,List.filter_append,List.length_append] at d
  rw [List.length_append] at a
  have := List.length_filter_le (fun g => act (val g)) H
  have size : H.length = (outputs.filter (fixes K c)).length := List.length_map _
  exact ⟨G,v,by omega,by omega⟩

theorem simultaneousRead (p : Valid F) (b : Character c) (h : focus F K) (n : K ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (e : key x = K) (q : key y = K) (ne : x ≠ y)
    (eq : effective F = over F)
    (save : ((outputs.filter fun x => !quiet x).filter c).length + 2 ≤
      ((keyReads F K).filter c).length) :
    ∃ G, Valid G ∧ (G.filter Triple.live).length + 3 ≤
      (F.filter Triple.live).length + (F.filter richGate).length ∧
      (G.filter charged).length + 3 ≤ (F.filter charged).length := by
  obtain ⟨G,v,l,t⟩ := simultaneousSlack p b h n mx my e q ne save
  exact ⟨G,v,by omega,t⟩

theorem focusedPrice (p : Valid F)
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    30 ≤ (F.filter Triple.live).length + (F.filter richGate).length ∨
      36 ≤ (F.filter charged).length := by
  obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
  obtain ⟨K,a⟩ := concentrate p out num z n
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.pair
  obtain ⟨c,b,r⟩ := twoSavings p out num z o a
  obtain ⟨G,v,k,j⟩ := simultaneousRead p b a.through a.live mx my e q ne (n.trans o.symm) r
  have := TwoGap.joint26 v
  have := Triple.sixteen v
  have := Triple.extraCost G
  have := split_charge G
  by_cases t : (G.filter Triple.helper).length ≤ 10
  · have := TwoGap.Shear.seven v t
    omega
  omega

theorem tightFocused77 (p : Valid F) (l : F.length ≤ 77) (cl : Clean F [5,6,7])
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    F.length = 77 ∧ (F.filter incoming).length = 15 ∧ full F = 0 ∧
      (F.filter extEntry).length = 12 ∧ (F.filter charged).length = 36 ∧
      visible F = 51 ∧ (F.filter Triple.live).length + (F.filter richGate).length = 29 := by
  obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
  obtain ⟨s,t⟩ := focused77 p cl low
  have := focused29 p low
  have := focusedPrice p low
  have := fees124 F
  have := twelve124 p (existsExit out)
  have b := arbitraryClean p cl
  change (F.filter Triple.live).length + TwoHoles.fees F + _ + _ + _ ≤ _ at b
  have := visiblePartition F
  have := (cleanLimits p cl).2.2.1
  exact ⟨by omega,num,by omega,by omega,by omega,by omega,by omega⟩

#print axioms tightFocused77
end
end MC.Cut.Strip.Fold.Triad.Exterior
