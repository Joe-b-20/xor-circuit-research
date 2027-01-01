import ReserveHigh
import LowRestore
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

/-- The projected list must keep distinct high keys from dry roots,
    in addition to the low gates required after output restoration. -/
theorem lowRead (p : Valid F) (b : Character c) (h : focus F K) (n : K ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (e : key x = K) (q : key y = K) (ne : x ≠ y)
    (eq : effective F = over F) :
    27 + ((keyReads F K).filter c).length ≤
      (F.filter Triple.live).length + (F.filter richGate).length +
      ((outputs.filter fun x => !quiet x).filter c).length := by
  have m : x ∈ wires F :=
    (List.Sublist.append ((List.filter_sublist).map val) List.filter_sublist).subset mx
  obtain ⟨L,w,u,r,l⟩ := projectKey p b h m e n
  have j := lowRestore (f:=tilt K c) p w u (fun x m a =>
    ⟨r _ (p.ok.2 _ m) a,tiltPair _ _ _⟩)
  change 26 ≤ (L.filter (fun g => act (val g))).length + (outputs.filter (fixes K c)).length at j
  have hi := reserveHigh eq b r
  have s := (List.filter_append_perm (fun g : Gate => act (val g)) L).length_eq
  rw [List.length_append] at s
  have := countUsed F K c
  have := countFixes outputs K c n
  have := twoK mx my e q ne
  unfold bitCost at l
  rw [countPorts]
  omega

theorem focused29 (p : Valid F)
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    29 ≤ (F.filter Triple.live).length + (F.filter richGate).length := by
  obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
  obtain ⟨K,a⟩ := concentrate p out num z n
  obtain ⟨x,mx,y,my,e,q,ne⟩ := a.pair
  obtain ⟨c,b,r⟩ := twoSavings p out num z o a
  have := lowRead p b a.through a.live mx my e q ne (n.trans o.symm)
  omega

theorem focused77 (p : Valid F) (cl : Clean F [5,6,7])
    (low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16) :
    65 + (F.filter extEntry).length + full F ≤ F.length ∧ 77 + full F ≤ F.length := by
  obtain ⟨_,_,_,_,out,_⟩ := exactJoint p.ok low
  have := focused29 p low
  have := fees124 F
  have := twelve124 p (existsExit out)
  have b := arbitraryClean p cl
  change (F.filter Triple.live).length + TwoHoles.fees F + _ + _ + _ ≤ _ at b
  have v : (TwoHoles.bank F).length =
      Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold full
  omega

theorem clean17 (p : Valid F) (l : F.length ≤ 76) (cl : Clean F [5,6,7]) :
    17 ≤ over F + (F.filter incoming).length + (F.filter aux2).length := by
  apply Nat.le_of_not_gt
  intro h
  have := (focused77 p cl (by omega)).2
  omega

#print axioms focused29
#print axioms focused77
#print axioms clean17
end
end MC.Cut.Strip.Fold.Triad.Exterior
