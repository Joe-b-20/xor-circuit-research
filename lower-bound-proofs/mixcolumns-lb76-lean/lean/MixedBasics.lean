import MixedFamily

namespace MC.Side.Optimal

def low (x : Val) : BitVec 4 := x.extractLsb' 0 4

def Opt (H : List Val) := ∃ l ∈ table, H.Perm l

def Tri (H : List Val) (x y z : BitVec 4) : Prop :=
  ∃ a ∈ base ++ targets ++ H, ∃ b ∈ base ++ targets ++ H,
    a ^^^ b ∈ base ++ targets ++ H ∧ low a = x ∧ low b = y ∧ low (a ^^^ b) = z ∧
    x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0

inductive Common (H K : List Val) : BitVec 4 → Prop
| unit {x} : x ∈ [1,2,4,8] → Common H K x
| step {x y z} : Common H K x → Common H K y → Tri H x y z → Tri K x y z → Common H K z

inductive Avoid (H : List Val) (z : Val) : Val → Prop
| base {x} : x ∈ MC.Side.base → x ≠ z → Avoid H z x
| step {x y} : Avoid H z x → Avoid H z y → (x ^^^ y ∈ targets ∨ x ^^^ y ∈ H) →
    x ^^^ y ≠ z → Avoid H z (x ^^^ y)

def Fresh (H : List Val) (z : Val) := z ∈ targets ++ H ∧
    ∃ x y, x ^^^ y = z ∧ low x ≠ 0 ∧ low y ≠ 0 ∧ Avoid H z x ∧ Avoid H z y

variable {H : List Val} {x : Val}

theorem labels (o : Opt H) (m : x ∈ H) :
    low x ∈ [1,2,4,8] ∨ ∃ t ∈ targets, low t = low x := by
  obtain ⟨h,r,p⟩ := o
  exact (show ∀ h ∈ table, ∀ x ∈ h, low x ∈ [1,2,4,8] ∨ ∃ t ∈ targets,
    low t = low x by native_decide) _ r x (p.mem_iff.mp m)

theorem clean (o : Opt H) :
    H.Nodup ∧ H.length = 5 ∧ ∀ x ∈ H, x ∉ base ∧ x ∉ targets := by
  obtain ⟨h,r,p⟩ := o
  obtain ⟨a,b,c⟩ := (show ∀ h ∈ table, h.Nodup ∧ h.length = 5 ∧
    ∀ x ∈ h, x ∉ base ∧ x ∉ targets by native_decide) _ r
  exact ⟨p.nodup_iff.mpr a, p.length_eq.trans b, fun x m => c x (p.mem_iff.mp m)⟩

end MC.Side.Optimal
