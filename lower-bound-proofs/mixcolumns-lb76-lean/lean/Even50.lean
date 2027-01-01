import Joint49
import OddFocus
import TiltEven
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
open TwoGap.Shear (odd)
variable {K : Mask} {c : Mask → Bool}

def evenActive (F : List Gate) := ∀ z ∈ wires F, act z → odd z = false

theorem overEven (p : Valid F) (e : evenActive F) :
    33 + over F ≤ (F.filter charged).length := by
  obtain ⟨G,v,r,s⟩ := sub p
  have h : ∀ g ∈ G.filter charged, act (val g) → odd (val g) = false := by
    intro g m j
    obtain ⟨x,q,d⟩ := List.mem_map.mp (s.subset (List.mem_map_of_mem m))
    obtain ⟨u,f,rfl⟩ := List.mem_map.mp q
    rw [←d,oddKey]
    rw [←d,actKey] at j
    exact e _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mp f).1)) j
  have w := evenCharge v h
  let Y := inputs.filter (fun x => !quiet x)
  have eq : Y.map key = Y := by native_decide
  have nd : ((G.filter charged).map val ++ Y).Nodup :=
    List.Nodup.sublist (List.Sublist.append (List.filter_sublist.map val) List.filter_sublist) (MC.Dual.wiresND v.fr)
  have incl : ((G.filter charged).map val ++ Y) ⊆ (base F).map key := by
    change _ ⊆ ((F.filter charged).map val ++ Y).map key
    rw [List.map_append,eq]
    exact (List.Sublist.append s (List.Sublist.refl Y)).subset
  have q := countExcess nd incl
  change ((G.filter charged).map val ++ Y).length + over F ≤
      ((F.filter charged).map val ++ Y).length at q
  simp only [List.length_append,List.length_map] at q
  omega

theorem evenRead (p : Valid F) (b : Character c) (h : focus F K) (n : K ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (e : key x = K) (q : key y = K) (ne : (x ^^^ y) &&& in12 ≠ 0)
    (one : effective F = 1) (par : evenActive F) (ke : odd K = false) :
    34 + ((keyReads F K).filter c).length ≤ (F.filter charged).length +
      ((outputs.filter fun x => !quiet x).filter c).length := by
  have m : x ∈ wires F := by
    exact (List.Sublist.append ((List.filter_sublist).map val) List.filter_sublist).subset mx
  obtain ⟨L,w,u,r,src,l⟩ := projectKeyTrace p b h m e n
  obtain ⟨G,v,back,j⟩ := restoreKeyTrace (f:=tilt K c) p w u (fun x m a =>
    ⟨r _ (p.ok.2 _ m) a,tiltPair _ _ _⟩)
  change (G.filter charged).length ≤ L.length + (outputs.filter (fixes K c)).length at j
  have vw : ∀ g ∈ G.filter charged, act (val g) → odd (val g) = false := by
    intro g t
    rcases back g t with i|⟨z,mz,eq⟩
    · obtain ⟨u,mu,eq⟩ := src _ i
      rw [eq]
      exact tiltEven p one h mx my e q ne par ke b u mu
    rw [eq,actKey,oddKey]
    exact par z (p.ok.2 z mz)
  have := evenCharge v vw
  have := countUsed F K c
  have := countFixes outputs K c n
  have := twoK mx my e q (fun h => ne (by simp [h]))
  unfold bitCost at l
  rw [countPorts]
  omega

theorem oddCharge (p : Valid F) (a : Concentrated F K) (par : evenActive F)
    (k : odd K = true) : 37 ≤ (F.filter charged).length := by
  have := oddFocus p a.through par k
  have := TwoGap.joint26 p
  rw [split_charge]
  omega

theorem even50 (p : Valid F) (par : evenActive F) :
    50 ≤ visible F + (F.filter aux2).length := by
  have s : (F.filter incoming).length + (F.filter charged).length ≤ visible F := by
    rw [split_charge,← Nat.add_assoc] <;> exact Seventh.counts F
  by_cases low : over F + (F.filter incoming).length + (F.filter aux2).length ≤ 16
  · obtain ⟨num,n,o,z,out,_⟩ := exactJoint p.ok low
    obtain ⟨K,a⟩ := (tightCharge p low).2
    by_cases k : odd K
    · have := oddCharge p a par k;omega
    obtain ⟨x,mx,y,my,e,q,ne⟩ := a.displaced
    obtain ⟨t,m,r⟩ := doubleRead p out num z o a
    have le := evenRead p (chiCharacter m) a.through a.live mx my e q ne n par (by simpa using k)
    rw [chiVisible m] at le
    omega
  have := overEven p par
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
