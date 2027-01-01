import LensOrigin
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

variable {t : Nat} {h : Gate}

/-- A coordinate imported at only one physical gate. The same gate can
occur in several of the eight programs. -/
structure Pivot (F : List Gate) (t : Nat) (h : Gate) : Prop where
  active : (val h).getLsbD t
  only : ∀ i g, entry F t i g → g = h

structure LocalPivot (F : List Gate) (t : Nat) (h : Gate) (r : Nat) : Prop where
  active : (val h).getLsbD t
  only : ∀ i g, block i = r → entry F t i g → g = h

theorem Pivot.restrict (q : Pivot F t h) (i : Nat) : LocalPivot F t h (block i) :=
  ⟨q.active,fun j g _ => q.only j g⟩

instance decAway (i t : Nat) : Decidable (awayAt i t) := inferInstanceAs (Decidable ((window i).getLsbD t = false))

def changeAt (t : Nat) (h : Gate) (i : Nat) (x : Mask) : Mask :=
  if awayAt i t ∧ x.getLsbD t then x ^^^ val h else x

def adjustAt (t : Nat) (h : Gate) (i : Nat) (g : Gate) : Gate :=
  (changeAt t h i g.1,changeAt t h i g.2)

theorem changeXor (t : Nat) (h : Gate) (i : Nat) (g : Gate) :
    val (adjustAt t h i g) = changeAt t h i (val g) := by
  simp only [val,adjustAt,changeAt,BitVec.getLsbD_xor]
  by_cases a : awayAt i t
  · cases b : g.1.getLsbD t <;> cases c : g.2.getLsbD t <;> simp [a] <;> bv_decide
  simp [a]

theorem changeZero (q : Pivot F t h) (d : awayAt i t) : changeAt t h i (val h) = 0 := by
  rw [changeAt,if_pos ⟨d,q.active⟩];simp

theorem changeOut (s : i ∈ positions) (m : x ∈ primary (col i)) :
    changeAt t h i x = x := by
  rw [changeAt,if_neg]
  exact fun a => Bool.eq_false_iff.mp (offTarget s a.1 m) a.2

theorem agree (p : Valid F) (q : LocalPivot F t h (block i)) (d : dropHigh i) (s : i ∈ positions)
    (v : x ∈ box (stage F) i F) (u : usedAt F i x) (n : x ∉ stage F) :
    changeAt t h i x = changeAt t h (i-1) x ∧ changeAt t h i x &&& stripe i = 0 := by
  have b := boxOut d v n
  have r : i=1 ∨ i=4 := by simpa [dropHigh] using d
  have win : window i = window (i-1) ||| stripe i := by rcases r with rfl|rfl <;> decide
  by_cases z : awayAt i t ∧ x.getLsbD t
  · obtain ⟨g,m,e,_⟩ := ((boxInfo _ _ _).2.2 _ v).resolve_left n
    have w : x ∈ wires F := e ▸ tailVal (List.mem_map_of_mem m)
    obtain ⟨j,l,k,_,eq,y⟩ := origin p w s z.1 u n z.2
    have f := q.only j l eq k;subst l
    have c := boxOut d (y _ v) (nonstage k.2.1)
    rw [changeAt,changeAt,if_pos z,if_pos ⟨prevAway d z.1,z.2⟩]
    exact ⟨rfl,by bv_decide⟩
  have a : ¬(awayAt (i-1) t ∧ x.getLsbD t) := by
    intro k
    have u := congrArg (fun y : Mask => y.getLsbD t) b
    have y : (stripe i).getLsbD t = false := by simpa [k.2] using u
    exact z ⟨by rw [awayAt,win,BitVec.getLsbD_or,k.1,y];rfl,k.2⟩
  rw [changeAt,changeAt,if_neg z,if_neg a]
  exact ⟨rfl,b⟩

def neededAt (t : Nat) (h : Gate) (i : Nat) (g : Gate) : Bool :=
  changeAt t h i (val g) != 0 && changeAt t h i g.1 != 0 && changeAt t h i g.2 != 0
def replay (F : List Gate) (t : Nat) (h : Gate) (i : Nat) (G : List Gate) :=
  (G.filter fun g => privateAt F i g && neededAt t h i g).map (adjustAt t h i)
def rerun (F : List Gate) (t : Nat) (h : Gate) : Bundle.Plan := ⟨F,fun i => replay F t h i F⟩

def Aux (F : List Gate) (t : Nat) (h : Gate) (i : Nat) :=
  ∀ x ∈ box (stage F) i F, usedAt F i x → x ∉ stage F →
    changeAt t h i x ∈ Bundle.supply (rerun F t h) i

theorem stageOperand (q : LocalPivot F t h (block i)) (m : g ∈ F) (s : i ∈ usesAt F g)
    (n : changeAt t h i (val g) ≠ 0) (b : x = g.1 ∨ x = g.2) (v : x ∈ stage F) :
    changeAt t h i x = x := by
  rw [changeAt,if_neg]
  intro a
  have f : g = h := q.only _ _ rfl ⟨m,s,a.1,by
    rcases b with rfl|rfl
    · exact .inl ⟨v,a.2⟩
    exact .inr ⟨v,a.2⟩⟩
  rw [f] at n;exact n (by rw [changeAt,if_pos ⟨a.1,q.active⟩];simp)

theorem runChange (p : Valid F) (q : LocalPivot F t h (block i)) (s : i ∈ positions)
    (b : Aux F t h i) (sub : G ⊆ F) (w : wellFormed G) :
    containsAll (Bundle.supply (rerun F t h) i) (replay F t h i G) ∧
    ∀ x ∈ wires G, usedAt F i x → x ∉ stage F →
      changeAt t h i x ∈ (replay F t h i G).map val ++ Bundle.supply (rerun F t h) i := by
  induction G with
  | nil => exact ⟨True.intro,fun _ m _ n => (n ((stageInfo p.fr).1 m)).elim⟩
  | cons g G ih =>
    obtain ⟨m,t1⟩ := List.cons_subset.mp sub
    obtain ⟨⟨l,r⟩,v⟩ := wf_cons.mp w
    obtain ⟨u,k⟩ := ih t1 v
    let A := (replay F t h i G).map val ++ Bundle.supply (rerun F t h) i
    have haveBoth (j : privateAt F i g) (n : changeAt t h i (val g) ≠ 0) :
        changeAt t h i g.1 ∈ A ∧ changeAt t h i g.2 ∈ A := by
      obtain ⟨l1,r1⟩ := p.closed g m _ s (Bool.and_eq_true_iff.mp j).1
      have fromS (x) (a : x = g.1 ∨ x = g.2) (y : x ∈ stage F) : changeAt t h i x ∈ A := by
        rw [stageOperand q m (List.mem_filter.mpr ⟨s,j⟩) n a y]
        exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl y))))
      constructor
      · by_cases a : g.1 ∈ stage F
        · exact fromS _ (.inl rfl) a
        exact k _ l l1 a
      by_cases a : g.2 ∈ stage F
      · exact fromS _ (.inr rfl) a
      exact k _ r r1 a
    have eq : replay F t h i (g::G) = if privateAt F i g && neededAt t h i g then
        adjustAt t h i g :: replay F t h i G else replay F t h i G := by
      rw [replay,List.filter_cons];split <;> rfl
    rw [eq];split
    next e =>
      simp only [neededAt,Bool.and_eq_true,bne_iff_ne] at e
      obtain ⟨l1,r1⟩ := haveBoth e.1 e.2.1.1
      refine ⟨⟨l1,r1,u⟩,?_⟩
      intro x y v n
      rw [List.map_cons,List.cons_append,changeXor]
      rcases List.mem_cons.mp y with rfl|y
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (k _ y v n)
    next e =>
      refine ⟨u,?_⟩
      intro x y v n
      rcases List.mem_cons.mp y with rfl|y
      · by_cases z : val g ∈ box (stage F) i F
        · exact List.mem_append.mpr (.inr (b _ z v n))
        by_cases d : changeAt t h i (val g) = 0
        · rw [d];exact List.mem_append.mpr (.inr List.mem_cons_self)
        have j : privateAt F i g := by simp [privateAt,v,z]
        obtain ⟨l1,r1⟩ := haveBoth j d
        have a : changeAt t h i (val g) = changeAt t h i g.1 ^^^ changeAt t h i g.2 := (changeXor t h i g).symm
        by_cases f : changeAt t h i g.1 = 0
        · simpa [a,f,A] using r1
        by_cases f1 : changeAt t h i g.2 = 0
        · simpa [a,f1,A] using l1
        simp only [neededAt,Bool.and_eq_true,bne_iff_ne] at e
        exact (e ⟨j,⟨d,f⟩,f1⟩).elim
      exact k _ y v n

end
end MC.Cut.Strip.Lens
