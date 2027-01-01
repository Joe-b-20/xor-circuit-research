import PeakCharges
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Dense MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 5200000
variable {gs : List Gate} {x y z h e v : Mask} {A B C : List (Mask × Mask)}

theorem pick (c : Region gs) (L : Word) (u : L.length < 3) :
    ∃ v, Charged gs v ∧ v ∉ L := by
  apply Classical.byContradiction
  intro k
  apply Nat.not_le_of_gt u
  apply rank c.ok
  intro g i
  by_cases a : chargeOf g = 0
  · rw [a];exact zero _
  exact memberSum (Classical.byContradiction (fun n => k ⟨_,collect c i a,n⟩))

theorem apart (p : Invoice gs x A) (q : Invoice gs y B) (n : x ≠ y) :
    ∀ a ∈ A, ∀ b ∈ B, a ≠ b := by
  intro a i b j e
  subst b
  exact n ((p.due _ i).2.symm.trans (q.due _ j).2)

theorem three (c : Region gs) :
    ∃ x y z A B C, Invoice gs x A ∧ Invoice gs y B ∧ Invoice gs z C ∧
       (A ++ B ++ C).Nodup ∧ A ++ B ++ C ⊆ gaps gs := by
  obtain ⟨x,⟨a,p⟩,_⟩ := pick c [] (by simp)
  obtain ⟨y,⟨b,q⟩,u⟩ := pick c [x] (by simp)
  obtain ⟨z,⟨d,r⟩,w⟩ := pick c [x,y] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at u w
  refine ⟨x,y,z,a,b,d,p,q,r,List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨p.nd,q.nd,apart p q (Ne.symm u)⟩,r.nd,?_⟩,?_⟩
  · intro l i m j e
    rcases List.mem_append.mp i with k|k
    · exact apart p r (Ne.symm w.1) _ k _ j e
    exact apart q r (Ne.symm w.2) _ k _ j e
  intro l i
  rcases List.mem_append.mp i with k|k
  · exact (List.mem_append.mp k).elim (fun a => (p.due _ a).1) (fun a => (q.due _ a).1)
  exact (r.due _ k).1

theorem minimum (c : Case gs) (p : Invoice gs x A) :
    2 ≤ A.length ∧ ((shadow gs).length = 0 → 6 ≤ A.length) ∧
    (shortage gs = 0 → 4 ≤ A.length) := by
  rcases p.size with k|⟨h,i,z,_⟩
  · omega
  have := List.length_pos_of_mem i
  have := largeBlock c i
  omega

theorem center (c : Case gs) (p : Invoice gs x A) (l : A.length < 4) :
    ∃ h ∈ shadow gs, ∃ a, missLinks true gs h = [a] ∧
      ∀ u ∈ A, u.1 = a ∨ u.2 = a := by
  obtain ⟨h,i,z,w⟩ := p.size.resolve_left (by omega)
  have t := (largeBlock c i).1
  unfold uCount at t z
  have k : (missLinks true gs h).length = 1 := by omega
  obtain ⟨a,m⟩ := List.length_eq_one_iff.mp k
  refine ⟨h,i,a,m,fun u j => ?_⟩
  simpa only [m,List.mem_singleton] using w u j

theorem sameCenter (c : Case gs) (p : Invoice gs x A) (l : A.length < 4)
    (u : (shadow gs).length ≤ 1) (i : h ∈ shadow gs) (m : missLinks true gs h = [y]) :
    ∀ r ∈ A, r.1 = y ∨ r.2 = y := by
  obtain ⟨b,j,a,e,k⟩ := center c p l
  have d : b = h := by
    apply Classical.byContradiction
    intro n
    have : 2 ≤ (shadow gs).length := subLen (xs:=[b,h]) (by simp [n]) (by simp [i,j])
    omega
  subst b
  rw [m] at e
  simp at e
  rwa [e]

theorem extra (c : Case gs) (a : 4 ≤ sat gs) (d : A.Nodup) (s : A ⊆ gaps gs)
    (k : ∀ r ∈ A, r.1 = x ∨ r.2 = x) :
    A.length + 2 ≤ (gaps gs).length := by
  let Q := Lane.loaded true gs
  let R := Q.erase x
  have n : (absent true gs).Nodup := (evenND c.fr).filter _
  have dn : Q.Nodup := n.filter _
  have dr : R.Nodup := dn.erase _
  have sub : R ⊆ Q := fun _ m => List.mem_of_mem_erase m
  have f := Lane.forced c.ok.1 c.fr R sub dr
  have l : 3 ≤ R.length := by
    change 4 ≤ Q.length at a
    by_cases v : x ∈ Q
    · rw [show R.length = Q.length-1 from List.length_erase_of_mem v];omega
    simpa [R,List.erase_of_not_mem v] using Nat.le_trans (by decide : 3 ≤ 4) a
  have b : 2 ≤ Lane.lostPairs R.length :=
    Nat.mul_le_mul (show 2 ≤ R.length-1 by omega) (show 1 ≤ R.length-2 by omega)
  have h : (A ++ holes true gs R).Nodup := by
    refine List.nodup_append.mpr ⟨d,(orderND dr dr).filter _,?_⟩
    intro p i q j eq
    subst q
    obtain ⟨m,t,_⟩ := (holeMem dr).mp j
    have o : x ∉ R := dn.not_mem_erase
    rcases k _ i with u|u
    · exact o (u ▸ m)
    exact o (u ▸ t)
  have p : A ++ holes true gs R ⊆ gaps gs := by
    intro v i
    rcases List.mem_append.mp i with m|m
    · exact s m
    obtain ⟨w,z,t⟩ := (holeMem dr).mp m
    exact (holeMem n).mpr ⟨(List.mem_filter.mp (sub w)).1,(List.mem_filter.mp (sub z)).1,t⟩
  have := subLen h p
  rw [List.length_append] at this
  omega

theorem impossible (c : Case gs) : False := by
  obtain ⟨x,y,z,A,B,C,p,q,r,d,s⟩ := three (region c)
  have l := subLen d s
  rw [List.length_append,List.length_append] at l
  have i := minimum c p
  have j := minimum c q
  have k := minimum c r
  obtain ⟨u,v,w,b⟩ := bound c
  have g : 0 < (shadow gs).length := by omega
  have t : 0 < shortage gs := by have := v g;omega
  have e := b g t
  have a : 4 ≤ sat gs := by omega
  have m : (shadow gs).length ≤ 1 := by omega
  obtain ⟨h,ih,o,mo,co⟩ := center c p (by omega)
  have extraG := extra (x:=o) c a d s (by
    intro v iv
    rcases List.mem_append.mp iv with cv|cv
    · rcases List.mem_append.mp cv with mv|mv
      · exact co _ mv
      exact sameCenter c q (by omega) m ih mo _ mv
    exact sameCenter c r (by omega) m ih mo _ cv)
  rw [List.length_append,List.length_append] at extraG
  omega

theorem ceiling (ok : Run true gs) (fr : Fresh gs) (n : gs.length = 76)
    (hi : score true gs ≤ 9) : X gs ≤ score true gs + 21 := by
  have := Ten.ceiling ok fr n (by omega)
  apply Int.le_of_not_gt
  intro low
  exact impossible ⟨ok,fr,n,hi,by omega⟩
end
#print axioms MC.Peak.ceiling
end MC.Peak
