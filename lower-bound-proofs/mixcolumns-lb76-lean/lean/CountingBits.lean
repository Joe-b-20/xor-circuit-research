import Capacity
import RankLoss

namespace MC.FourTerm
open MC.Short MC.Sharing
set_option maxHeartbeats 2000000

def packBits : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * packBits bs

def unpackBits : Nat → Nat → List Bool
  | 0, _ => []
  | n+1, i => (i%2 == 1) :: unpackBits n (i/2)

theorem packSize (u : List Bool) : packBits u < 2^u.length := by
  induction u with
  | nil => decide
  | cons a u ih =>
    rw [packBits,List.length_cons,Nat.pow_succ];split <;> omega

theorem packInj {u v : List Bool} (n : u.length = v.length) (e : packBits u = packBits v) :
    u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons a u ih =>
    cases v with
    | nil => simp at n
    | cons b v =>
      simp only [List.length_cons,Nat.succ.injEq] at n
      rw [packBits,packBits] at e
      have k : a = b ∧ packBits u = packBits v := by
        cases a <;> cases b <;> simp at * <;> omega
      rw [k.1,ih n k.2]

theorem unpackSpec {n i : Nat} (h : i < 2^n) :
    (unpackBits n i).length = n ∧ packBits (unpackBits n i) = i := by
  induction n generalizing i with
  | zero => simpa [unpackBits,packBits] using (show 0 = i by simp at h;omega)
  | succ n ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨k,e⟩ := ih (i := i/2) (by omega)
    rw [unpackBits,List.length_cons,k,packBits,e]
    refine ⟨rfl,?_⟩
    simp only [beq_iff_eq];split <;> omega

theorem assign {S : Word} (nd : S.Nodup) (dis : ∀ x ∈ S, x ∉ inputs)
    (t : List Bool) (ht : t.length = S.length) :
    ∃ f : Test, Zero f inputs ∧ S.map f = t := by
  induction S generalizing t with
  | nil =>
    have h : t = [] := List.eq_nil_of_length_eq_zero ht
    exact ⟨fun _ => false,fun _ _ => rfl,h.symm⟩
  | cons a S ih =>
    cases t with
    | nil => simp at ht
    | cons b t =>
      obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨f,hf,m⟩ := ih nd (fun _ h => dis _ (List.mem_cons_of_mem _ h)) t (Nat.succ.inj ht)
      let g := fun x => if x = a then b else f x
      refine ⟨g,?_,?_⟩
      · intro x h
        exact Eq.trans (if_neg (fun (p : x = a) => dis _ List.mem_cons_self (p ▸ h))) (hf x h)
      · have old : S.map g = S.map f := by
          apply List.map_congr_left
          intro x hx
          exact if_neg (fun (e : x = a) => fresh (e ▸ hx))
        rw [List.map_cons,old,m,show g a = b by simp [g]]

theorem linear (f g : Test) (t : Word) :
    parity (fun x => f x ^^ g x) t = (parity f t ^^ parity g t) := by
  induction t with
  | nil => rfl
  | cons x t ih =>
    unfold parity at *
    simp only [List.foldr_cons,ih]
    simp only [Bool.xor_assoc]
    rw [Bool.xor_left_comm (g x)]

theorem bitCostOnInputs {D : List Word} {W S : Word}
    (nd : W.Nodup) (dis : ∀ x ∈ W, x ∉ inputs) (sub : W ⊆ S)
    (determines : Determines S) (test : ∀ f, Zero f inputs → Pass f D → Rule S f) :
    W.length ≤ D.length := by
  classical
  have existsF (i : Nat) : ∃ f : Test, i < 2^W.length →
      Zero f inputs ∧ W.map f = unpackBits W.length i := by
    by_cases hi : i < 2^W.length
    · obtain ⟨f,p⟩ := assign nd dis _ (unpackSpec hi).1
      exact ⟨f,fun _ => p⟩
    · exact ⟨fun _ => false,fun h => (hi h).elim⟩
  let f := fun i => Classical.choose (existsF i)
  have ok (i : Nat) (hi : i < 2^W.length) :
      Zero (f i) inputs ∧ W.map (f i) = unpackBits W.length i :=
    Classical.choose_spec (existsF i) hi
  let code := fun i => packBits (D.map (parity (f i)))
  have ran (i : Nat) : code i ∈ List.range (2^D.length) := by
    apply List.mem_range.mpr
    simpa only [List.length_map] using packSize (D.map (parity (f i)))
  have sep : ∀ i ∈ List.range (2^W.length), ∀ j ∈ List.range (2^W.length),
      code i = code j → i = j := by
    intro i hi j hj eq
    have ai := List.mem_range.mp hi
    have aj := List.mem_range.mp hj
    obtain ⟨zi,vi⟩ := ok i ai
    obtain ⟨zj,vj⟩ := ok j aj
    have same : D.map (parity (f i)) = D.map (parity (f j)) :=
      packInj (by simp) eq
    let diff := fun x => f i x ^^ f j x
    have pass : Pass diff D := by
      intro t h
      have e := List.map_inj_left.mp same t h
      unfold diff
      rw [linear,e,Bool.xor_self]
    have zd : Zero diff inputs := fun x h => by simp [diff,zi x h,zj x h]
    have z := determines diff (test _ zd pass) zd
    have agree : W.map (f i) = W.map (f j) := by
      apply List.map_congr_left
      intro x h
      have ke := z x (sub h)
      unfold diff at ke
      revert ke
      generalize f i x = a; generalize f j x = b
      cases a <;> cases b <;> decide
    rw [vi,vj] at agree
    exact (unpackSpec ai).2.symm.trans ((congrArg packBits agree).trans (unpackSpec aj).2)
  have n := RankLoss.fit code List.nodup_range (fun i _ => ran i) sep
  rw [List.length_range,List.length_range] at n
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp n

theorem boundaryCost {H : Word} {D : List Word}
    (nd : H.Nodup) (apart : ∀ x ∈ H, x ∉ B) (determines : Determines (H ++ B))
    (test : ∀ f, Zero f inputs → Pass f D → Rule (H ++ B) f) :
    H.length + 32 ≤ D.length := by
  have ax : (inputs ++ outputs).Nodup := boundary
  obtain ⟨_,no,dis⟩ := List.nodup_append.mp ax
  have nw : (H ++ outputs).Nodup := List.nodup_append.mpr ⟨nd,no,
    fun x m y k e => apart x m (List.mem_append.mpr (.inr (e.symm ▸ k)))⟩
  have sep (x) (m : x ∈ H ++ outputs) (i : x ∈ inputs) : False := by
    rcases List.mem_append.mp m with h|h
    · exact apart x h (List.mem_append.mpr (.inl i))
    exact dis _ i _ h rfl
  have sub : H ++ outputs ⊆ H ++ B := by
    intro x m
    rcases List.mem_append.mp m with h|o
    · exact List.mem_append.mpr (.inl h)
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr o)))
  have k := bitCostOnInputs nw sep sub determines test
  rwa [List.length_append,axes.1] at k

end MC.FourTerm
