import Boundary76
namespace MC.Peak
open MC.Distance MC.Short MC.Sharing MC.Reverse MC.Ten MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 3200000
variable {gs : List Gate} {K : Word} {x : Mask}

def close (gs : List Gate) := (absent true gs).filter fun e => decide (Near e 4)
def far (gs : List Gate) := (absent true gs).filter fun e => !decide (Near e 4)
def keep (gs : List Gate) := (wires gs).filter fun x => !(far gs).contains x

theorem partition (gs : List Gate) :
    (close gs).length + (far gs).length = (absent true gs).length :=
  Five.splitLength _ _

theorem away (m : x ∈ far gs) : oddMask x = false ∧ ¬ Near x 4 ∧ x ∈ wires gs := by
  simp only [far,absent,evens,List.mem_filter] at m
  exact ⟨by simpa using m.1.1.2,by simpa using m.2,List.mem_append.mpr (.inl m.1.1.1)⟩

theorem stay (m : x ∈ wires gs) (o : oddMask x = true ∨ Near x 4) : x ∈ keep gs := by
  have n : x ∉ far gs := fun i => o.elim (by have := (away i).1; simp [this]) (away i).2.1
  simp [keep,m,n]

theorem dim (ok : Run true gs) (c : core true ⊆ K) :
    3 ≤ (gs.filter (neededStep shade K)).length := by
  let V : Word := [32,96,128]
  have k : sums V ⊆ sums (seeds shade K gs) := by
    apply included
    intro v m
    obtain ⟨x,i,a⟩ := atoms.2.2 _ m
    rw [← seen (i:=1) a (by decide)]
    exact trackedGrowth shade (fun y j => seen (i:=1) (atoms.1 y j) (by decide)) K ok.1 x (ok.2 i) (c i)
  have h := subLen (show (sums V).Nodup by decide +kernel) k
  rw [sumsize,sumsize,seeds,List.length_map] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem lower (ok : Run true gs) (fr : Fresh gs) :
    3 + (far gs).length + (gs.filter (respected shade (keep gs))).length ≤ gs.length := by
  let K := keep gs
  let M := shade
  have c : core true ⊆ K := fun x m => stay (ok.2 m) (.inl (boundary_odd true x m))
  have n : (wires gs).Nodup := by
    clear ok c K
    induction gs with
    | nil => exact (List.nodup_append.mp (endpoints true).2.2.2.2.2.2.1).1
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fr.1,ih fr.2⟩
  have s : ((wires gs).filter K.contains).length ≤ K.length :=
    subLen (n.filter _) fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have p : (inputs.filter K.contains) = inputs := List.filter_eq_self.mpr fun x i =>
    List.contains_iff_mem.mpr (c (List.mem_append.mpr (.inl i)))
  have a (L : List Gate) : (L.filter (neededStep M K)).length +
      (L.filter (respected M K)).length = ((L.map val).filter K.contains).length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      have r : respected M K g = true → K.contains (val g) = true := fun i =>
        List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp i).1 _ (by simp [eqn])
      have z : neededStep M K g = (K.contains (val g) && !respected M K g) := rfl
      simp only [List.filter_cons,List.map_cons,z]
      cases l : K.contains (val g) <;> cases k : respected M K g <;>
        simp only [Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
          Bool.false_eq_true,if_true,if_false,List.length_cons] <;> try omega
      have := r k;rw [l] at this;contradiction
  rw [wires,List.filter_append,List.length_append,p,← a] at s
  have w := dim ok c
  have l : (far gs).length ≤ ((wires gs).filter (far gs).contains).length :=
    subLen (((evenND fr).filter _).filter _) fun _ i =>
      List.mem_filter.mpr ⟨(away i).2.2,List.contains_iff_mem.mpr i⟩
  have z := Five.splitLength (wires gs) (far gs).contains
  change _ + K.length = _ at z
  unfold wires at l z
  rw [List.length_append,List.length_map] at z
  change 3 + _ + (gs.filter (respected M K)).length ≤ _
  change 3 ≤ (gs.filter (neededStep M K)).length at w
  omega

theorem count {G : List Gate} (wf : wellFormed G) (fr : Fresh G)
    (L : List (Mask × Mask))
    (all : ∀ g ∈ G, respected shade K g = true ∨ 1 ≤ Dense.tax true g ∨
        ∃ h e, Mixed true g h e ∧ (h,e) ∈ L) :
    (G.length : Int) ≤ Y G + HH true G + (G.filter (respected shade K)).length + L.length := by
  induction G generalizing L with
  | nil => simp [Y,HH,hh]
  | cons g G ih =>
    have w := (wf_cons.mp wf).2
    rw [List.length_cons,show Y (g::G) = ee g + Y G by simp [Y],
      show HH true (g::G) = (charge (core true) oddMask g : Int) + HH true G by simp [HH,hh],
      List.filter_cons]
    have nn := Dense.taxNonneg true g
    unfold Dense.tax at nn
    have base := ih w fr.2 L (fun x a => all x (List.mem_cons_of_mem _ a))
    rcases all g List.mem_cons_self with v|u|⟨h,e,m,paid⟩
    · rw [if_pos v,List.length_cons];omega
    · unfold Dense.tax at u;split <;> (try rw [List.length_cons]) <;> omega
    obtain ⟨_,_,_,b,_,p⟩ := m
    have r := ih w fr.2 (L.erase (h,e)) (by
      intro k a
      rcases all k (List.mem_cons_of_mem _ a) with v|u|⟨j,z,t,i⟩
      · exact .inl v
      · exact .inr (.inl u)
      refine .inr (.inr ⟨j,z,t,(List.mem_erase_of_ne ?_).mpr i⟩)
      rintro eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨_,_,_,d,_,q⟩ := t
      have same := (eqn_xor p).symm.trans (eqn_xor q)
      have bd : b = d := by bv_decide
      rw [bd] at p
      exact fr.1 (allWires w a (q.mem_iff.mpr (p.mem_iff.mp (by simp [eqn])))))
    rw [List.length_erase_of_mem paid] at r
    have := List.length_pos_of_mem paid
    split <;> (try rw [List.length_cons]) <;> omega

theorem paid {g : Gate} {a b e : Mask} (wf : wellFormed gs) (i : g ∈ gs)
    (p : (eqn g).Perm [a,b,e]) (o : oddMask a = true) (l : b ∈ core true)
    (n : Near e 4) : respected shade (keep gs) g = true := by
  have na : Near a 5 := (eqn_xor p).symm ▸ (atom l).add n
  have q := quiet p na (atom l) n (by decide) (by decide) (by decide) (by decide)
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,beq_iff_eq.mpr q⟩
  intro x m
  apply List.contains_iff_mem.mpr
  apply stay (allWires wf i m)
  have t := p.mem_iff.mp m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at t
  rcases t with rfl|rfl|rfl
  · exact .inl o
  · exact .inl (boundary_odd true _ l)
  exact .inr n

theorem strongCut (ok : Run true gs) (fr : Fresh gs) :
    3 + ((far gs).length : Int) ≤ Y gs + HH true gs +
      ((shadow gs).length : Int) * (far gs).length := by
  have l := lower ok fr
  have a := count (K:=keep gs) ok.1 fr ((shadow gs).flatMap fun h => (far gs).map fun e => (h,e)) (by
    intro g mg
    by_cases k : 1 ≤ Dense.tax true g
    · exact .inr (.inl k)
    by_cases u : bb true g = true
    · obtain ⟨x,mx,y,my,z,mz,p⟩ := Dense.boundaryEq mg u
      exact .inl (paid ok.1 mg p (boundary_odd true _ mx) my ((pair mz).le (by decide)))
    obtain ⟨x,e,m⟩ := (mixed_or_paid true g).resolve_left (by
      simp [counted,u];unfold Dense.tax at k;omega)
    have mx := m
    obtain ⟨_,ox,oe,b,mb,p⟩ := m
    by_cases v : Near e 4
    · exact .inl (paid ok.1 mg p ox mb v)
    have w := allWires ok.1 mg
    have ex := eqn_xor p
    have j : x ∈ shadow gs :=
      (oddCase (w (p.mem_iff.mpr (by simp))) ox).resolve_left fun h =>
        v ((show e = b ^^^ x by bv_decide).symm ▸ (atom mb).add h)
    have d : e ∈ far gs := by
      have n : e ∉ listed true gs := fun i => v ((pair i).le (by decide))
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr
        ⟨evenMem true (w (p.mem_iff.mpr (by simp))) oe,by simp [n]⟩,by simp [v]⟩
    exact .inr (.inr ⟨x,e,mx,List.mem_flatMap.mpr ⟨x,j,List.mem_map.mpr ⟨e,d,rfl⟩⟩⟩))
  have len (S : Word) : (S.flatMap fun h => (far gs).map fun e => (h,e)).length = S.length * (far gs).length := by
    induction S with
    | nil => simp
    | cons h S ih => simp [ih,Nat.add_mul,Nat.add_comm]
  rw [len] at a
  rw [← Int.natCast_mul]
  omega
end
#print axioms MC.Peak.strongCut
end MC.Peak
