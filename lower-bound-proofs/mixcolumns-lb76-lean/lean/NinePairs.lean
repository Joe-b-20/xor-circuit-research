import NineCover
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense MC.PrivateHelper
set_option maxHeartbeats 4100000
noncomputable section
variable {gs : List Gate} {i j k x h : Mask} {W H : Word}

theorem limited (c : Nine gs) (m : h ∈ helpers false gs) :
    4 ≤ uCount false gs h → rCount false gs h = 0 := by
  intro big
  obtain ⟨i,j,k,a,b,e,ij,ik,jk⟩ := boxes c
  obtain ⟨x,W,t⟩ := cover9 c a b e ij ik jk
  by_cases p : h = i
  · subst h;exact a.2.1
  by_cases q : h = j
  · subst h;exact b.2.1
  by_cases r : h = k
  · subst h;exact e.2.1
  have d : (B gs h).Nodup := ((evenND c.fr).filter _).filter _
  obtain ⟨V,d₁,s₁,l₁,n₁⟩ := trim9 c m a.1 p d (List.Subset.refl _)
  obtain ⟨U,d₂,s₂,l₂,n₂⟩ := trim9 c m b.1 q d₁ s₁
  obtain ⟨T,_,s₃,l₃,n₃⟩ := trim9 c m e.1 r d₂ (fun _ w => s₁ (s₂ w))
  have l : 0 < T.length := by change 4 ≤ (B gs h).length at big;omega
  obtain ⟨y,my⟩ := List.exists_mem_of_length_pos l
  rcases t.cover _ (linkMem.mp (s₁ (s₂ (s₃ my)))).1 with o|o|o
  · exact False.elim (l₁ _ (s₂ (s₃ my)) o)
  · exact False.elim (l₂ _ (s₃ my) o)
  exact False.elim (l₃ _ my (t.inThird o))

def balance (r u : Nat) :=
  2*weightedU r u - (3*((r+u:Nat):Int) - 12 + 4*isFull r u + 3*eligible r u)

theorem prices9 : ∀ r ∈ List.range 4, ∀ u ∈ List.range 5,
    3 ≤ r+u → (4 ≤ u → r=0) → 0 ≤ six 9 r u ∧
    (six 9 r u = 0 → dark r u % 3 = 0 ∧ 0 ≤ balance r u ∧ (balance r u = 0 → u ≠ 2)) := by
  decide +kernel

theorem sum9 (c : Nine gs) (g : Graph gs) (sub : H ⊆ helpers false gs) :
    let v := 2*total false gs H weightedU - (3*((allContacts false gs H).length:Int) -
      12*(H.length:Int) + 4*total false gs H isFull + 3*total false gs H eligible)
    L6 gs H = 0 → total false gs H dark % 3 = 0 ∧ 0 ≤ v ∧
    (v = 0 → ∀ h ∈ H, uCount false gs h ≠ 2) := by
  induction H with
  | nil => simp [total,allContacts]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have r : rCount false gs h ≤ 3 := (repLimit c.ok.1 c.fr m).1
    have l := (tight c g).2.1
    have a := maxBlock c g m (by omega)
    obtain ⟨j,k⟩ := prices9 _ (List.mem_range.mpr (Nat.lt_succ_of_le r)) _
      (List.mem_range.mpr (Nat.lt_succ_of_le a)) (c.low h m) (limited c m)
    dsimp only
    intro z
    have w := (local9 c s).1
    have f : L6 gs (h::H) = six 9 (rCount false gs h) (uCount false gs h) + L6 gs H := by
      rw [L6,total_cons,c.q,L6,c.q]
    obtain ⟨x,y,t⟩ := k (by omega)
    obtain ⟨d,e,u⟩ := ih s (by omega)
    simp only [total_cons,allContacts,List.flatMap_cons,List.length_append,List.length_map,
      Int.natCast_add,List.length_cons,Int.natCast_one,balance,rCount,uCount] at e u y t x ⊢
    refine ⟨?_,by omega,?_⟩
    · rw [Int.add_emod,d,x];decide
    intro p b mb
    rcases List.mem_cons.mp mb with rfl|mb
    · exact t (by omega)
    exact u (by omega) _ mb

theorem noPair (c : Nine gs) : ∀ h ∈ helpers false gs, uCount false gs h ≠ 2 := by
  have g := graph c
  obtain ⟨s,_,_,l,n,_,f,z,k⟩ := tight c g
  obtain ⟨d,j,u⟩ := sum9 c g (List.Subset.refl _) l
  have w := account9 c
  have a : sat gs ≤ stat false gs eligible := available c.ok.1 c.fr false
  have b := c.caps
  have y := c.h
  have even : R gs % 3 = 0 := d
  have maxA : A gs ≤ 8 := by omega
  apply u
  simp only [hits,size,full,stat,Z] at *
  omega
end
#print axioms MC.Rim.noPair
end MC.Rim
