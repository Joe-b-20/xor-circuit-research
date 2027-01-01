import Paint
import Count
namespace MC.FourTerm
open MC.Short MC.Sharing MC.Paint
set_option maxHeartbeats 3000000

abbrev B := core false

/-- Each new mask can be formed as the XOR of three earlier odd masks.
The list of extensions is in reverse order. -/
inductive Builds : Word → Prop where
  | start : Builds []
  | step {L : Word} {a b c r : Mask} : Builds L →
      a ∈ L ++ inputs → b ∈ L ++ inputs → c ∈ L ++ inputs →
      r = a ^^^ b ^^^ c → Builds (r::L)

def Stores (S : Word) (x : Mask) : Prop :=
  if oddMask x then x ∈ S else ∃ a ∈ S, ∃ b ∈ S, x = a ^^^ b

theorem stores_more {S : Word} {x : Mask} (r : Mask) (h : Stores S x) :
    Stores (r::S) x := by
  unfold Stores at *
  split at h
  · rename_i m; rw [if_pos m]; exact List.mem_cons_of_mem _ h
  · rename_i m; rw [if_neg m]
    obtain ⟨a,ha,b,hb,e⟩ := h
    exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,e⟩

/-- The first pair of every step must be among the actual even gate values. -/
inductive Uses (P : Word) : Word → Prop where
  | start : Uses P []
  | step {L : Word} {a b c r : Mask} : Uses P L →
      a ∈ L ++ inputs → b ∈ L ++ inputs → c ∈ L ++ inputs →
      a ^^^ b ∈ P → r = a ^^^ b ^^^ c → Uses P (r::L)

theorem Uses.builds {P L : Word} (p : Uses P L) : Builds L := by
  induction p with
  | start => exact .start
  | step _ i j k _ e ih => exact .step ih i j k e

/-- The two-input gates with two odd operands are precisely the steps
that require no new ternary operation. Every other gate costs one. -/
theorem convertWithPairs {gs : List Gate} (hw : wellFormed gs = true)
    (P : Word) (support : ∀ x ∈ wires gs, oddMask x = false → x ∈ P) :
    ∃ L, Uses P L ∧ L.length + joins gs = gs.length ∧
      ∀ x ∈ wires gs, Stores (L ++ inputs) x := by
  induction gs with
  | nil =>
    refine ⟨[],.start,rfl,?_⟩
    intro x hx
    have m : x ∈ inputs := hx
    rw [Stores,if_pos (boundary_odd false x (by simp [core,m]))]
    exact m
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,wf⟩ := wf_cons.mp hw
    obtain ⟨L,p,size,s⟩ := ih wf (fun x m => support x (List.mem_cons_of_mem _ m))
    have l := s _ ha
    have r := s _ hb
    have more (z : Mask) (good : Uses P (z::L))
        (free : oo g = false) (v : Stores (z::(L ++ inputs)) (val g)) :
        ∃ L, Uses P L ∧ L.length + joins (g::gs) = (g::gs).length ∧
          ∀ x ∈ wires (g::gs), Stores (L ++ inputs) x := by
      refine ⟨z::L,good,?_,?_⟩
      · unfold joins at *
        simp [free];omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl|t
      · exact v
      · exact stores_more z (s x t)
    unfold Stores at l r
    cases a : oddMask g.1 <;> cases b : oddMask g.2 <;>
      simp only [a,b,Bool.false_eq_true,if_false,if_true] at l r
    · obtain ⟨i,hi,j,hj,u⟩ := l
      obtain ⟨k,hk,m,hm,v⟩ := r
      refine more (i ^^^ j ^^^ k) (.step p hi hj hk (u ▸ support g.1 (List.mem_cons_of_mem _ ha) a) rfl) (by simp [oo,a]) ?_
      rw [Stores,val,if_neg (by simp [odd_additive _ _,a,b])]
      exact ⟨_,List.mem_cons_self,m,List.mem_cons_of_mem _ hm,
        by rw [u,v,BitVec.xor_assoc (i ^^^ j) k m]⟩
    · obtain ⟨i,hi,j,hj,u⟩ := l
      refine more (val g) (.step p hi hj r (u ▸ support g.1 (List.mem_cons_of_mem _ ha) a) (by rw [val,u])) (by simp [oo,a]) ?_
      rw [Stores,if_pos (by simp [val,odd_additive _ _,a,b])]
      exact List.mem_cons_self
    · obtain ⟨i,hi,j,hj,u⟩ := r
      refine more (val g) (.step p hi hj l (u ▸ support g.2 (List.mem_cons_of_mem _ hb) b)
        (by rw [val,u,BitVec.xor_comm g.1]))
        (by simp [oo,b]) ?_
      rw [Stores,if_pos (by simp [val,odd_additive _ _,a,b])]
      exact List.mem_cons_self
    · refine ⟨L,p,?_,?_⟩
      · unfold joins at *
        simp [oo,a,b];omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl|t
      · rw [Stores,if_neg (by simp [val,odd_additive _ _,a,b])]
        exact ⟨_,l,_,r,rfl⟩
      · exact s x t

theorem convert {gs : List Gate} (hw : wellFormed gs = true) :
    ∃ L, Builds L ∧ L.length + joins gs = gs.length ∧
      ∀ x ∈ wires gs, Stores (L ++ inputs) x := by
  obtain ⟨L,u,n,h⟩ := convertWithPairs hw (wires gs) (fun _ m _ => m)
  exact ⟨L,u.builds,n,h⟩

def Rule (S : Word) (f : Test) :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a ^^^ b = c ^^^ d →
    (f a ^^ f b) = (f c ^^ f d)

def Determines (S : Word) :=
  ∀ f, Rule S f → Zero f inputs → Zero f S

theorem builds_determine {L : Word} (b : Builds L) : Determines (L ++ inputs) := by
  induction b with
  | start => exact fun _ _ h => h
  | @step L a b c r _ ha hb hc eq ih =>
    intro f rule inp
    have old : Zero f (L ++ inputs) := by
      apply ih f _ inp
      exact fun u m v n w k z l => rule u (List.mem_cons_of_mem _ m) v
        (List.mem_cons_of_mem _ n) w (List.mem_cons_of_mem _ k) z (List.mem_cons_of_mem _ l)
    have check := rule a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
      r List.mem_cons_self c (List.mem_cons_of_mem _ hc)
      (by rw [eq,BitVec.xor_assoc (a ^^^ b),BitVec.xor_self,BitVec.xor_zero])
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · simpa [old _ ha,old _ hb,old _ hc] using check.symm
    · exact old _ m

theorem boundary : B.Nodup := by decide +kernel
theorem axes : outputs.length = 32 ∧ inputs.length = 32 := by decide +kernel

theorem compress {gs : List Gate} (hc : Computes gs) :
    ∃ H : Word, H.Nodup ∧ (∀ h ∈ H, h ∉ B) ∧ Determines (H ++ B) ∧
      32 + H.length + joins gs ≤ gs.length := by
  obtain ⟨L,b,n,s⟩ := convert hc.1
  have sub : B ⊆ L ++ inputs := by
    intro x m
    have odd := boundary_odd false x m
    change x ∈ inputs ++ outputs at m
    rcases List.mem_append.mp m with i|o
    · exact List.mem_append.mpr (.inr i)
    have p := s x (hc.2 _ o)
    rwa [Stores,if_pos odd] at p
  let H := distinct (L.filter fun x => decide (x ∉ B))
  have mH (x : Mask) : x ∈ H ↔ x ∈ L ∧ x ∉ B := by
    simp [H,mem_distinct,List.mem_filter]
  have nd : H.Nodup := distinct_nodup _
  have toOld : H ++ B ⊆ L ++ inputs := by
    intro x m
    rcases List.mem_append.mp m with u|u
    · exact List.mem_append.mpr (.inl ((mH _).mp u).1)
    · exact sub u
  have toNew : L ++ inputs ⊆ H ++ B := by
    intro x m
    by_cases i : x ∈ B
    · exact List.mem_append.mpr (.inr i)
    have k : x ∉ inputs := fun h => i (List.mem_append.mpr (.inl h))
    exact List.mem_append.mpr (.inl ((mH _).mpr ⟨(List.mem_append.mp m).resolve_right k,i⟩))
  refine ⟨H,nd,fun x m => ((mH x).mp m).2,?_,?_⟩
  · intro f rule inp x m
    apply builds_determine b f _ inp x (toOld m)
    exact fun _ h _ i _ j _ k => rule _ (toNew h) _ (toNew i) _ (toNew j) _ (toNew k)
  · have nd' : (H ++ B).Nodup := List.nodup_append.mpr ⟨nd,boundary,
        fun a ma b mb e => ((mH a).mp ma).2 (e.symm ▸ mb)⟩
    have le := Sharing.length_le nd' (fun _ h => toOld h)
    have sizeB : B.length = 64 := by decide +kernel
    rw [List.length_append,List.length_append,sizeB,axes.2] at le
    omega

#print axioms MC.FourTerm.compress
end MC.FourTerm
