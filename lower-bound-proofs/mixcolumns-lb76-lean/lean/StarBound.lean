import Flat
import Greedy
namespace MC.Distance
open MC.Sharing MC.Slots
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

theorem select {A L : List Term} (nd : A.Nodup) (sub : A ⊆ L) :
    ∃ U, U.Sublist L ∧ A.Perm U := by
  induction L generalizing A with
  | nil =>
    have : A = [] := by
      cases A with
      | nil => rfl
      | cons x xs => exact absurd (sub List.mem_cons_self) (by simp)
    subst A;exact ⟨[],.slnil,.nil⟩
  | cons x L ih =>
    by_cases h : x ∈ A
    · have small : A.erase x ⊆ L := by
        intro y m
        exact (List.mem_cons.mp (sub (List.mem_of_mem_erase m))).resolve_left
          (by rintro rfl;exact nd.not_mem_erase m)
      obtain ⟨U,u,p⟩ := ih (nd.erase _) small
      exact ⟨x::U,.cons₂ x u,(List.perm_cons_erase h).trans (.cons x p)⟩
    obtain ⟨U,u,p⟩ := ih nd (by
      intro y m
      exact (List.mem_cons.mp (sub m)).resolve_left (by rintro rfl; exact h m))
    exact ⟨U,.cons x u,p⟩

theorem nonzero {A L : List Term} (f : Free L)
    (nd : (A.map Prod.fst).Nodup) (sub : A ⊆ L) (ne : A ≠ []) : (fold A).2 ≠ 0 := by
  have all : A.Nodup := by
    clear sub ne
    induction A with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨n,d⟩ := List.nodup_cons.mp nd
      exact List.nodup_cons.mpr ⟨fun p => n (List.mem_map.mpr ⟨_,p,rfl⟩),ih d⟩
  obtain ⟨U,u,p⟩ := select all sub
  have w : fold A = fold U := p.foldr_eq' (f := combine) (by
    intro x _ y _ z
    simp [combine];constructor <;> ac_rfl) (0,0)
  rw [w]
  exact f _ u (by intro h;subst U;exact ne (List.eq_nil_of_length_eq_zero p.length_eq))

theorem appendSum (A B : List Term) : (fold (A ++ B)).2 = (fold A).2 ^^^ (fold B).2 := by
  induction A with
  | nil => simp [fold]
  | cons x xs ih =>
    change x.2 ^^^ (fold (xs ++ B)).2 = x.2 ^^^ (fold xs).2 ^^^ (fold B).2
    rw [ih,BitVec.xor_assoc]

def armPair (n : Nat) (a : List Nat) :=
  a ≠ [] ∧ a.foldl (· ^^^ ·) 0 = n ∧ (a.map cost).sum ≤ 6

theorem shape {i : Nat} (hi : i ∈ positions) :
    ∃ n a b c d, armPair n a ∧ armPair n b ∧ armPair n c ∧ armPair n d ∧
    a.Sublist (star i) ∧ b.Sublist (star i) ∧ c.Sublist (star i) ∧ d.Sublist (star i) ∧
    (a ++ b ++ c ++ d).Nodup := by
  have small : i < 5 := List.mem_range.mp hi
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,[2,3],[4,5],[8,9],[16,17],?_⟩;unfold armPair;decide +kernel
  · refine ⟨2,[1,3],[4,6],[8,10],[16,18],?_⟩;unfold armPair;decide +kernel
  · refine ⟨4,[1,5],[2,6],[8,12],[16,20],?_⟩;unfold armPair;decide +kernel
  · refine ⟨8,[1,9],[2,10],[4,12],[16,24],?_⟩;unfold armPair;decide +kernel
  · refine ⟨16,[1,17],[2,18],[4,20],[8,24],?_⟩;unfold armPair;decide +kernel

theorem armValue {L A : List Term} {S : Word} {n : Nat}
    (ok : ∀ r ∈ L, valid S r) (sub : A.Sublist L) (p : armPair n (A.map Prod.fst)) :
    ∃ x, Slices.light (eval S n) x ∧ (fold A).2 = BitVec.ofNat 32 n ^^^ stamp x := by
  obtain ⟨_,e,b⟩ := p
  rw [fstFold,Nat.zero_xor] at e
  obtain ⟨x,y,r,d,l⟩ := summed (fun r h => ok r (sub.subset h))
  rw [e] at r l
  refine ⟨x,?_,l⟩
  have a : mix x ^^^ eval S n = y := by rw [← r];bv_decide
  unfold Slices.light;rw [a];omega

theorem starFalse {S : Word} {L A B C D : List Term} {n : Nat} (f : Free L)
    (ok : ∀ r ∈ L, valid S r) (a : A.Sublist L) (b : B.Sublist L)
    (c : C.Sublist L) (d : D.Sublist L)
    (u : armPair n (A.map Prod.fst)) (v : armPair n (B.map Prod.fst))
    (w : armPair n (C.map Prod.fst)) (t : armPair n (D.map Prod.fst))
    (nd : (A.map Prod.fst ++ B.map Prod.fst ++ C.map Prod.fst ++ D.map Prod.fst).Nodup) : False := by
  have diff {P Q : List Term} (p : P.Sublist L) (q : Q.Sublist L)
      (r : armPair n (P.map Prod.fst)) (g : (P.map Prod.fst ++ Q.map Prod.fst).Nodup) :
      (fold P).2 ≠ (fold Q).2 := by
    have k := nonzero (A:=P ++ Q) f (by rw [List.map_append];exact g)
      (List.append_subset.mpr ⟨p.subset,q.subset⟩)
      (by intro e;exact r.1 (by rw [(List.append_eq_nil_iff.mp e).1];rfl))
    intro e;apply k;rw [appendSum,e];simp
  have full := nonzero (A:=A ++ B ++ C ++ D) f (by simp only [List.map_append];exact nd)
    (by simp only [List.append_subset];exact ⟨⟨⟨a.subset,b.subset⟩,c.subset⟩,d.subset⟩)
    (by intro e;simp only [List.append_eq_nil_iff] at e;exact u.1 (by rw [e.1.1.1];rfl))
  simp only [appendSum] at full
  have subnd (i j k l : Bool) :
      ((if i then A.map Prod.fst else []) ++ (if j then B.map Prod.fst else []) ++
        (if k then C.map Prod.fst else []) ++ (if l then D.map Prod.fst else [])).Nodup := by
    have m (i : Bool) (P : List Term) : (if i then P.map Prod.fst else []).Sublist (P.map Prod.fst) := by
      cases i <;> simp
    exact nd.sublist ((((m i A).append (m j B)).append (m k C)).append (m l D))
  have ab := diff a b u (by simpa using subnd true true false false)
  have ac := diff a c u (by simpa using subnd true false true false)
  have ad := diff a d u (by simpa using subnd true false false true)
  have bc := diff b c v (by simpa using subnd false true true false)
  have bd := diff b d v (by simpa using subnd false true false true)
  have cd := diff c d w (by simpa using subnd false false true true)
  obtain ⟨_,ha,ea⟩ := armValue ok a u
  obtain ⟨_,hb,eb⟩ := armValue ok b v
  obtain ⟨_,hc,ec⟩ := armValue ok c w
  obtain ⟨_,hd,ed⟩ := armValue ok d t
  apply Slices.flat ha hb hc hd
  simp only [ea,eb,ec,ed] at ab ac ad bc bd cd full
  unfold Slices.different
  bv_decide

theorem seven {S : Word} {L : List Term} (p : ∀ r ∈ L, valid S r) (f : Free L)
    (l : (L.map Prod.fst).Sublist pool) : L.length ≤ 7 := by
  apply Nat.le_of_not_lt;intro big
  obtain ⟨i,hi,e⟩ := forced_star l (distance p f) (by rw [List.length_map];omega)
  obtain ⟨n,a,b,c,d,u,v,w,t,sa,sb,sc,sd,nd⟩ := shape hi
  rw [← e] at sa sb sc sd
  obtain ⟨A,m,rfl⟩ := List.sublist_map_iff.mp sa
  obtain ⟨B,q,rfl⟩ := List.sublist_map_iff.mp sb
  obtain ⟨C,r,rfl⟩ := List.sublist_map_iff.mp sc
  obtain ⟨D,s,rfl⟩ := List.sublist_map_iff.mp sd
  exact starFalse f p m q r s u v w t nd

#print axioms MC.Distance.seven
end MC.Distance
