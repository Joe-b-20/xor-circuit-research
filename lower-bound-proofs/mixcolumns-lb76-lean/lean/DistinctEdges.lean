import Transpose
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def sidonTest (B : Word) := B.all fun a => B.all fun b => B.all fun c =>
  a == b || a == c || b == c || !B.contains (a ^^^ b ^^^ c)

theorem sidonAll (t : Bool) : sidonTest (core t) = true := by cases t <;> native_decide

theorem sidon {t : Bool} {a b c d : Mask} (ha : a ∈ core t) (hb : b ∈ core t)
    (hc : c ∈ core t) (hd : d ∈ core t) (e : a ^^^ b = c ^^^ d) :
    a = b ∨ a = c ∨ a = d := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (sidonAll t) _ ha) _ hb) _ hc
  have z : a ^^^ b ^^^ c = d := by rw [e,BitVec.xor_comm c d,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  simp [z,hd] at h
  rcases h with (x|x)|x
  · exact .inl x
  · exact .inr (.inl x)
  · subst b;rw [BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at z;exact .inr (.inr z)

def label (g : Gate) : Mask :=
  if oddMask g.1 then (if oddMask g.2 then val g else g.2) else g.1

def entry (t : Bool) (g : Gate) (a b : Mask) :=
  a ∈ core t ∧ b ∈ core t ∧ label g = a ^^^ b ∧
    (∀ w ∈ eqn g, w = a ∨ w = b ∨ w = label g) ∧
    a ∈ eqn g ∧ b ∈ eqn g ∧ label g ∈ eqn g

theorem makeEntry (t : Bool) (g : Gate) (h : bb t g = true) :
    ∃ a b, entry t g a b := by
  simp only [bb,edge,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,kindB] at h
  have oe : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  rcases h with (⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩
  · refine ⟨g.1,g.2,a,b,?_⟩
    simp [label,boundary_odd _ _ a,boundary_odd _ _ b,eqn,val]
  · have l := boundary_odd _ _ a
    have r := boundary_odd _ _ b
    rw [oe,l] at r
    have n : oddMask g.2 = false := by simpa using r
    refine ⟨val g,g.1,b,a,?_⟩
    rw [label,if_pos l,if_neg (by simp [n])]
    refine ⟨?_,by simp [eqn]⟩
    rw [val,BitVec.xor_comm g.1 g.2,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  · have l := boundary_odd _ _ a
    have r := boundary_odd _ _ b
    rw [oe,l] at r
    have n : oddMask g.1 = false := by simpa using r
    refine ⟨val g,g.2,b,a,?_⟩
    rw [label,if_neg (by simp [n])]
    refine ⟨?_,by simp [eqn]⟩
    rw [val,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]

theorem allWires {g : Gate} {gs : List Gate} (wf : wellFormed gs) (m : g ∈ gs) :
    eqn g ⊆ wires gs := by
  induction gs with
  | nil => simp at m
  | cons k ks ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    rcases List.mem_cons.mp m with rfl|h
    · simp [eqn,List.cons_subset,l,r]
    exact fun _ n => List.mem_cons_of_mem _ (ih w h n)

theorem noShared {t : Bool} {g k : Gate} {gs : List Gate} (wf : wellFormed (g::gs))
    (fresh : val g ∉ wires gs) (m : k ∈ gs) (hg : bb t g = true) (hk : bb t k = true) :
    label g ≠ label k := by
  intro same
  obtain ⟨a,b,ha,hb,eq,h,ia,ib,_⟩ := makeEntry t g hg
  obtain ⟨c,d,hc,hd,f,_,ic,id,il⟩ := makeEntry t k hk
  obtain ⟨⟨x,y⟩,w⟩ := wf_cons.mp wf
  have sub := allWires w m
  have e : a ^^^ b = c ^^^ d := eq.symm.trans (same.trans f)
  have labelIn : label g ∈ wires gs := same.symm ▸ sub il
  have ne : a ≠ b := by
    intro r; subst b
    rw [BitVec.xor_self] at eq
    unfold label at eq labelIn
    split at eq <;> try split at eq
    · rename_i h₁ h₂
      simp [h₁,h₂] at labelIn
      exact fresh labelIn
    · apply fresh;rw [val,eq,BitVec.xor_zero];exact x
    · apply fresh;rw [val,eq,BitVec.zero_xor];exact y
  apply fresh
  rcases h (val g) (by simp [eqn]) with r|r|r
  · rw [r]
    rcases (sidon ha hb hc hd e).resolve_left ne with i|i
    · exact i.symm ▸ sub ic
    · exact i.symm ▸ sub id
  · rw [r]
    rw [BitVec.xor_comm] at e
    rcases (sidon hb ha hc hd e).resolve_left (Ne.symm ne) with i|i
    · exact i.symm ▸ sub ic
    · exact i.symm ▸ sub id
  · exact r.symm ▸ labelIn

theorem boundedBB {gs : List Gate} (t : Bool) (wf : wellFormed gs) (fr : Fresh gs) :
    (gs.filter (bb t)).length ≤ (gs.filter (token t)).length := by
  have nd : ((gs.filter (bb t)).map label).Nodup := by
    induction gs with
    | nil => simp
    | cons g gs ih =>
      have k := ih (wf_cons.mp wf).2 fr.2
      rw [List.filter_cons]
      split
      · rename_i h
        refine List.nodup_cons.mpr ⟨?_,k⟩
        intro m
        obtain ⟨a,u,e⟩ := List.mem_map.mp m
        obtain ⟨i,j⟩ := List.mem_filter.mp u
        exact noShared wf fr.1 i h j e.symm
      exact k
  have s : ∀ x ∈ (gs.filter (bb t)).map label, x ∈ (gs.filter (token t)).map val := by
    intro x m
    obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,j⟩ := List.mem_filter.mp u
    obtain ⟨a,b,ha,hb,e,_,_,_,l⟩ := makeEntry t g j
    have z : oddMask (label g) = false := by
      rw [e,odd_additive _ _,boundary_odd t _ ha,boundary_odd t _ hb];rfl
    have out : label g ∈ gs.map val := by
      rcases List.mem_append.mp (allWires wf i l) with q|q
      · exact q
      have := boundary_odd t (label g) (List.mem_append.mpr (.inl q))
      simp [z] at this
    obtain ⟨y,k,r⟩ := List.mem_map.mp out
    refine List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨k,?_⟩,r⟩
    rw [token,r,beq_iff_eq]
    exact pairKind t _ z (e.symm ▸ in_pairs ha hb)
  simpa only [List.length_map] using Sharing.length_le nd s
end MC.Reverse
