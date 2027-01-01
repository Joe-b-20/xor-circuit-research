import CoreOuter
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5500000
noncomputable section
open Classical
variable {gs : List Gate} {h i x y e : Mask}

theorem shortND (s : Outer gs) : (close gs).Nodup := (aND s.c.fr).filter _

theorem singleFee (s : Outer gs) (m : h ∈ shadow gs) :
    amt gs h fine ≤ A gs ∧ amt gs h bill6 ≤ D gs :=
  let p := (payments s ((ndOdd s.c.fr).filter _) (List.Subset.refl _)).2.2.2.1 _ (List.mem_filter.mp m).1
  ⟨p.1,p.2.1⟩

theorem chargeBoth (s : Outer gs) (m : h ∈ helpers true gs) (n : i ∈ helpers true gs) (d : h ≠ i) :
    amt gs h bill6 + amt gs i bill6 ≤ D gs ∧ amt gs h basic + amt gs i basic ≤ A gs + K gs :=
  ((payments s ((ndOdd s.c.fr).filter _) (List.Subset.refl _)).2.2.2.2 h m i n d).2

theorem rZero (m : h ∈ shadow gs) : rCount true gs h = 0 :=
  of_decide_eq_true (List.mem_filter.mp m).2

theorem hasPatch (s : Outer gs) (m : h ∈ shadow gs) :
    1 ≤ (patch gs h).length ∧ ((patch gs h).length = 1 →
      2 ≤ A gs ∧ 6 ≤ D gs ∧ (longAt gs h).length ≠ 0) := by
  have p := singleFee s m
  have n := (costs s).none
  simp only [amt,fine,bill6,rZero m] at p
  by_cases a : (patch gs h).length = 0
  · simp [a] at p;exact (n p.1 p.2).elim
  refine ⟨by omega,?_⟩
  intro b
  by_cases v : (longAt gs h).length = 0
  · simp [b,v] at p;exact (n p.1 p.2).elim
  simp [b,v] at p;exact ⟨p.1,p.2,v⟩

theorem nearFive (s : Outer gs) (m : h ∈ shadow gs) : Near h 5 := by
  obtain ⟨_,p⟩ := List.exists_mem_of_length_pos (hasPatch s m).1
  obtain ⟨n,_,a,u,_⟩ := patchInfo p
  exact u.symm ▸ (atom a).add n

def Free (gs : List Gate) (h : Mask) :=
  h ∈ shadow gs ∧ (longAt gs h).length = 0

theorem freeFacts (s : Outer gs) (m : Free gs h) :
    2 ≤ (patch gs h).length ∧ 4 ≤ A gs ∧ 6 ≤ D gs ∧
    b gs = 3 ∧ lossQ gs ≤ 6 ∧ lossQ gs+2 < 2*(close gs).length := by
  have q := hasPatch s m.1
  have j : 2 ≤ (patch gs h).length := by have := m.2;omega
  have p := singleFee s m.1
  have a : (patch gs h).length ≠ 0 := by omega
  have c : (patch gs h).length ≠ 1 := by omega
  simp [amt,fine,bill6,rZero m.1,a,c,m.2] at p
  exact ⟨j,p.1,p.2,(costs s).alone p.1 p.2⟩

theorem solo (s : Outer gs) (m : Free gs h) (n : Free gs i) : h = i := by
  apply Classical.byContradiction;intro d
  have p := (freeFacts s m).1
  have q := (freeFacts s n).1
  have t := payments s ((ndOdd s.c.fr).filter _) (List.Subset.refl _) |>.2.2.2.2
    h (List.mem_filter.mp m.1).1 i (List.mem_filter.mp n.1).1 d
  have a : amt gs h fine + amt gs i fine ≤ A gs := t.1
  have b : amt gs h bill6 + amt gs i bill6 ≤ D gs := t.2.1
  simp [amt,fine,bill6,rZero m.1,rZero n.1,m.2,n.2,show (patch gs h).length ≠ 0 by omega,
    show (patch gs i).length ≠ 0 by omega,show (patch gs h).length ≠ 1 by omega,
    show (patch gs i).length ≠ 1 by omega] at a b
  exact (costs s).two a b

theorem sameFar (s : Outer gs) (a : x ∈ far gs) (b : y ∈ far gs) : x = y := by
  obtain ⟨v,e⟩ := List.length_eq_one_iff.mp (farOne s)
  rw [e,List.mem_singleton] at a b
  exact a.trans b.symm

theorem attached (s : Outer gs) (m : h ∈ shadow gs) (a : e ∈ far gs) (n : ¬Free gs h) :
    At gs e h := by
  have l : 0 < (longAt gs h).length := Nat.pos_of_ne_zero (fun v => n ⟨m,v⟩)
  obtain ⟨x,i⟩ := List.exists_mem_of_length_pos l
  rw [sameFar s a (longSub gs h i)]
  exact ⟨m,(linkMem.mp i).2⟩

theorem anchorFar (s : Outer gs) (m : e ∈ far gs) (z : b gs = 3) : ∃ h, At gs e h := by
  apply Classical.byContradiction; intro no
  have ok := s.c.ok
  have l := Peak.lower ok s.c.fr
  have a := Peak.count (K:=keep gs) ok.1 s.c.fr [] (by
    intro g mg
    by_cases k : 1 ≤ Dense.tax true g
    · exact .inr (.inl k)
    by_cases u : bb true g = true
    · obtain ⟨x,mx,y,my,v,mv,p⟩ := Dense.boundaryEq mg u
      exact .inl (paid ok.1 mg p (boundary_odd true _ mx) my ((Ten.pair mv).le (by decide)))
    obtain ⟨x,f,mix⟩ := (mixed_or_paid true g).resolve_left (by
      simp [counted,u];unfold Dense.tax at k;omega)
    obtain ⟨_,ox,oe,b,mb,p⟩ := mix
    by_cases v : Near f 4
    · exact .inl (paid ok.1 mg p ox mb v)
    have w := allWires ok.1 mg
    have ex := eqn_xor p
    have j : x ∈ shadow gs :=
      (oddCase (w (p.mem_iff.mpr (by simp))) ox).resolve_left fun h =>
        v ((show f = b ^^^ x by bv_decide).symm ▸ (atom mb).add h)
    have d : f ∈ far gs := List.mem_filter.mpr
      ⟨Peak.unlisted (w (p.mem_iff.mpr (by simp))) oe (fun t => v (t.le (by decide))),by simp [v]⟩
    apply False.elim
    apply no
    rw [sameFar s m d]
    exact ⟨x,j,b,mb,g,mg,p⟩)
  have := farOne s
  simp only [List.length_nil] at a
  unfold b at z;omega
end
#print axioms MC.Island.anchorFar
end MC.Island
