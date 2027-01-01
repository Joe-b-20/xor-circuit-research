import DualMass
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 5900000
set_option maxRecDepth 7000
variable {t : Bool} {F T : List Gate} {U : Word} {h k z x : Mask}
abbrev Packet := List Word

/-- A mask separates two of the listed descriptions. -/
def responds (t : Bool) (L : Packet) (z : Mask) :=
  L.any fun A => L.any fun B => test2 t A B z

theorem detected {tag : Gate → Mask} {g : Gate} (p : Duality t F T U)
    (v : Reads t F tag) (a : Rich t F h) (i : g ∈ F)
    (r : responds t (bucket t h) (tag g)) :
    ∃ e ∈ listed t F, Touch F (core t) h e ∧ e ∈ eqn g ∧
      ∀ u ∈ eqn g, oddMask u = false → u = e := by
  obtain ⟨f,b,agr⟩ := v g i
  obtain ⟨A,l,m⟩ := List.any_eq_true.mp r
  obtain ⟨B,n,w⟩ := List.any_eq_true.mp m
  have full := (repLimit p.ok.1 p.fr a.1).2 a.2
  have get (A) (ma : A ∈ bucket t h) (s : signal t A (tag g) ≠ f h) :
      ∃ e ∈ listed t F, Touch F (core t) h e ∧ e ∈ eqn g ∧
        ∀ u ∈ eqn g, oddMask u = false → u = e := by
    obtain ⟨e,me,u⟩ := (fullSpec full).2 _ ma
    obtain ⟨P,x⟩ := build a.1 u
    have q : g ∈ P := by
      apply Classical.byContradiction;intro miss
      have off : P.contains g = false := by simp [miss]
      exact s (by rw [x.response _ i _ b _ agr,off,Bool.xor_false])
    obtain ⟨d,md,_,_,_,_,_,_,j,mj,_,_,perm,_⟩ := u
    exact ⟨e,me,⟨d,md,j,mj,perm⟩,x.mem _ q,x.even _ q⟩
  by_cases k : signal t A (tag g) = f h
  · apply get _ n
    intro s
    rw [test2,s,k,Bool.xor_self] at w;contradiction
  exact get _ l k

/-- A positive-weight mask cannot distinguish triples for two different full helpers. -/
theorem unique (p : Duality t F T U) (a : Rich t F h) (b : Rich t F k)
    (i : z ∈ U) (r : responds t (bucket t h) z) (s : responds t (bucket t k) z) : h = k := by
  obtain ⟨tag,e,v⟩ := realize p.ok p.fr p.recd
  rw [e] at i
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp i
  obtain ⟨x,o,A,mem,_⟩ := detected p v a m r
  obtain ⟨y,_,B,_,other⟩ := detected p v b m s
  have eq := other x mem (listedEven o)
  subst y
  exact exclusive p.ok.1 p.fr ((repLimit p.ok.1 p.fr a.1).2 a.2)
    ((repLimit p.ok.1 p.fr b.1).2 b.2) A B

theorem noBoth (p : Duality t F T U) (a : Rich t F h) (b : Rich t F k) (ne : h ≠ k)
    (i : z ∈ U) :
    (responds t (bucket t h) z && responds t (bucket t k) z) = false := by
  apply Bool.eq_false_iff.mpr
  intro g
  exact ne (unique p a b i (Bool.and_eq_true_iff.mp g).1 (Bool.and_eq_true_iff.mp g).2)

theorem two (p : Duality t F T U) (m : h ∈ helpers t F) (n : 2 ≤ rCount t F h) :
    ∃ A ∈ bucket t h, ∃ B ∈ bucket t h, A ≠ B ∧ mass (!t) T (test2 t A B) = 4 := by
  have k : (repLinks t F h).Nodup := (listedND p.ok.1 p.fr _).filter _
  obtain ⟨e,d,s,j,ne⟩ : ∃ e d, e ∈ repLinks t F h ∧ d ∈ repLinks t F h ∧ e ≠ d := by
    unfold rCount at n
    generalize repLinks t F h = L at n k ⊢
    match L with
    | [] | [_] => simp at n
    | e::d::_ => exact ⟨e,d,by simp,by simp,by simp at k;exact k.1.1⟩
  have get (x) (i : x ∈ repLinks t F h) := witness3 (helperOk m).1
    (listedRep (linkMem.mp i).1) (linkMem.mp i).2
  obtain ⟨A,i,u⟩ := get e s
  obtain ⟨B,l,w⟩ := get d j
  obtain ⟨P,a⟩ := build m u
  obtain ⟨Q,b⟩ := build m w
  obtain ⟨tag,r,tags⟩ := realize p.ok p.fr p.recd
  have q := four p.fr r tags a b (listedEven (linkMem.mp s).1) ne
  refine ⟨A,i,B,l,?_,by rw [p.bill,q]⟩
  rintro rfl
  have z : test2 t A A = fun _ => false := by funext x;simp [test2]
  rw [z,List.filter_eq_nil_iff.mpr (by simp)] at q;contradiction

theorem three (p : Duality t F T U) (m : Rich t F h) :
    ∃ A B C, (bucket t h).Perm [A,B,C] ∧
      mass (!t) T (test3 t A B C) = 2 ∧ mass (!t) T (test3 t B C A) = 2 ∧
      mass (!t) T (test3 t C A B) = 2 := by
  have nd : (repLinks t F h).Nodup := (listedND p.ok.1 p.fr _).filter _
  have l := m.2
  unfold rCount at l
  obtain ⟨e,d,x,E⟩ : ∃ e d x, repLinks t F h = [e,d,x] := by
    generalize repLinks t F h = L at l ⊢
    match L with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at l
  rw [E] at nd
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  have get (x) (i : x ∈ repLinks t F h) := witness3 (helperOk m.1).1
    (listedRep (linkMem.mp i).1) (linkMem.mp i).2
  have u : e ∈ repLinks t F h := by simp [E]
  have v : d ∈ repLinks t F h := by simp [E]
  have w : x ∈ repLinks t F h := by simp [E]
  obtain ⟨A,i,g⟩ := get e u
  obtain ⟨B,j,k⟩ := get d v
  obtain ⟨C,o,s⟩ := get x w
  obtain ⟨P,a⟩ := build m.1 g
  obtain ⟨Q,b⟩ := build m.1 k
  obtain ⟨R,c⟩ := build m.1 s
  obtain ⟨tag,r,tags⟩ := realize p.ok p.fr p.recd
  have oe := listedEven (linkMem.mp u).1
  have od := listedEven (linkMem.mp v).1
  have ox := listedEven (linkMem.mp w).1
  have ed := nd.1.1
  have ex := nd.1.2
  have dx := nd.2.1
  have ab := singled p.fr r tags a b c oe od ed ex dx
  have bc := singled p.fr r tags b c a od ox dx (Ne.symm ed) (Ne.symm ex)
  have ca := singled p.fr r tags c a b ox oe (Ne.symm ex) (Ne.symm dx) ed
  refine ⟨A,B,C,?_,by rw [p.bill,ab],by rw [p.bill,bc],by rw [p.bill,ca]⟩
  have neq {A B C : Word} (q : (U.filter (test3 t A B C)).length = 2) : A ≠ B := by
    rintro rfl
    have z : test3 t A A C = fun _ => false := by funext x;simp [test3,test2]
    rw [z,List.filter_eq_nil_iff.mpr (by simp)] at q;contradiction
  have len : (bucket t h).length ≤ 3 := multiplicity t h
  change A ∈ bucket t h at i
  change B ∈ bucket t h at j
  change C ∈ bucket t h at o
  have b' := (List.mem_erase_of_ne (Ne.symm (neq ab))).mpr j
  have c' := (List.mem_erase_of_ne (Ne.symm (neq bc))).mpr
    ((List.mem_erase_of_ne (neq ca)).mpr o)
  have perm := (List.perm_cons_erase i).trans (.cons _
    ((List.perm_cons_erase b').trans (.cons _ (List.perm_cons_erase c'))))
  rw [perm.length_eq] at len
  simp only [List.length_cons] at len
  rw [List.eq_nil_of_length_eq_zero (by omega : ((((bucket t h).erase A).erase B).erase C).length = 0)] at perm
  exact perm
#print axioms MC.Dual.unique
#print axioms MC.Dual.three
end MC.Dual
