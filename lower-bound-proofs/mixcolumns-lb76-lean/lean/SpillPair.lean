import JointView
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b c : Gate}

/-- Crossing gates with information on both sides of the input mask. -/
def mixed (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  across F whole B g && decide (val g &&& M ≠ 0 ∧ val g &&& ~~~M ≠ 0)

def carriers (F : List Gate) (B : Nat → Bool) (M : Mask) := F.filter (mixed F B M)

def ext (M : Mask) (g : Gate) := val g &&& ~~~M

def Pairing (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ∃ a ∈ carriers F B M, ∃ b ∈ carriers F B M, a ≠ b ∧ ext M a = ext M b ∧
    (Child a b ∨ ∃ g ∈ F, across F whole B g ∧ val g &&& M = val g ∧
       g.1 = val a ∧ g.2 = val b)

def Triple (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ∃ a ∈ carriers F B M, ∃ b ∈ carriers F B M, ∃ g ∈ carriers F B M,
    [a,b,g].Nodup ∧ g.1 = val a ∧ g.2 = val b ∧
    [ext M a,ext M b,ext M g].Nodup ∧ ext M g = ext M a ^^^ ext M b

theorem mx (u : g ∈ carriers F B M) :
    g ∈ F ∧ across F whole B g ∧ val g &&& M ≠ 0 ∧ ext M g ≠ 0 := by
  obtain ⟨m,c⟩ := List.mem_filter.mp u
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp c
  exact ⟨m,a,of_decide_eq_true b⟩

theorem mix (m : g ∈ F) (t : across F whole B g) (l : val g &&& M ≠ 0)
    (n : val g &&& M ≠ val g) : g ∈ carriers F B M := by
  have e : val g &&& ~~~M ≠ 0 := by exact fun v => n (by bv_decide)
  exact List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨t,decide_eq_true ⟨l,e⟩⟩⟩

theorem mixedParent (p : Valid F) (w : Window B M)
    (m : g ∈ F) (t : across F whole B g)
    (s : x = g.1 ∨ x = g.2) (n : x &&& M ≠ x) (l : x &&& M ≠ 0) :
    ∃ a ∈ carriers F B M, val a = x ∧ a ≠ g := by
  have h : x ∉ stage F := by
    intro q
    exact n ((stageProject p w (List.mem_cons_of_mem 0 q)).resolve_left l)
  obtain ⟨a,u,rfl,v,d⟩ := acrossParent p m t s h
  exact ⟨a,mix u v l n,rfl,d⟩

theorem payment (p : Valid F) (w : Window B M) (m : g ∈ F) (t : across F whole B g)
    (paid : mustPay M g) (l : val g &&& M ≠ 0) :
    Pairing F B M ∨ Triple F B M := by
  obtain ⟨x,y,h⟩ := of_decide_eq_true paid
  by_cases u : g.1 &&& M = g.1
  · obtain ⟨a,v,k,d⟩ := mixedParent p w m t (.inr rfl) (h.resolve_left (not_not.mpr u)) y
    have n : val g &&& M ≠ val g := by
      have := h.resolve_left (not_not.mpr u)
      unfold val;bv_decide
    exact .inl ⟨a,v,g,mix m t l n,d,by unfold ext;rw [k];unfold val;bv_decide,.inl (.inr k)⟩
  obtain ⟨a,v,k,d⟩ := mixedParent p w m t (.inl rfl) u x
  by_cases j : g.2 &&& M = g.2
  · have n : val g &&& M ≠ val g := by unfold val;bv_decide
    exact .inl ⟨a,v,g,mix m t l n,d,by unfold ext;rw [k];unfold val;bv_decide,.inl (.inl k)⟩
  obtain ⟨b,f,e,r⟩ := mixedParent p w m t (.inr rfl) j y
  have ne : a ≠ b := by
    intro z;subst b;have h := k.symm.trans e
    apply l;unfold val;bv_decide
  by_cases clean : val g &&& M = val g
  · exact .inl ⟨a,v,b,f,ne,by unfold ext;rw [k,e];unfold val at clean;bv_decide,
      .inr ⟨g,m,t,clean,k.symm,e.symm⟩⟩
  have x1 := (mx v).2.2.2
  have x2 := (mx f).2.2.2
  have x3 := (mx (mix m t l clean)).2.2.2
  have s : ext M g = ext M a ^^^ ext M b := by unfold ext;rw [k,e];unfold val;bv_decide
  have s1 : ext M a ≠ ext M b := by bv_decide
  have s2 : ext M a ≠ ext M g := by bv_decide
  have s3 : ext M b ≠ ext M g := by bv_decide
  exact .inr ⟨a,v,b,f,g,mix m t l clean,by simp [ne,d,r],k.symm,e.symm,by simp [s1,s2,s3],s⟩

theorem two (q : Pairing F B M ∨ Triple F B M) :
    2 ≤ (carriers F B M).length := by
  rcases q with ⟨a,u,b,v,ne,_⟩ | ⟨a,u,b,v,g,w,d,_⟩
  · exact subLen (xs:=[a,b]) (by simp [ne]) (by simp [u,v])
  have e := subLen (ys:=carriers F B M) d (by simp [u,v,w])
  simp at e;omega

def otherParts (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) :=
  ((carriers F B M).filter (fun a => a != g)).map (ext M)

theorem dependent (q : Pairing F B M ∨ Triple F B M) :
    ∃ g ∈ carriers F B M, ext M g ≠ 0 ∧ ext M g ∈ sums (otherParts F B M g) := by
  have t {a g : Gate} (u : a ∈ carriers F B M) (d : a ≠ g) : ext M a ∈ sums (otherParts F B M g) :=
    MC.Reverse.memberSum (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨u,by simp [d]⟩,rfl⟩)
  rcases q with ⟨a,u,b,v,ne,e,_⟩ | ⟨a,u,b,v,g,w,d,_,_,_,e⟩
  · exact ⟨b,v,(mx v).2.2.2,e ▸ t u ne⟩
  simp at d
  exact ⟨g,w,(mx w).2.2.2,by rw [e];exact Innovations.add (t u d.1.2) (t v d.2)⟩
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
