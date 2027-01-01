import RippleTransfer
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}

theorem suppress (p : Wave F r a φ) (q : Wave F r d ψ)
    (m : z ∈ arrivals F r) : ¬Flow.active F (mix a d φ ψ) z.1 z.2 := by
  obtain ⟨w,u,_,n⟩ := arrival.mp m
  obtain ⟨t,k⟩ := bitOf n
  obtain ⟨_,_,v,h⟩ := (portBit p.ok w u).mp k
  have aux (T) (l : T ∈ stage F) (s : T.getLsbD t) : mix a d φ ψ z.1 T = 0 := by
    rw [base p q l]
    apply Classical.byContradiction;intro k
    exact Trail.visible (Lens.intact (List.mem_filter.mp u).1
      ((stageInfo p.ok.fr).2.2.1 _ l) k) s v
  rcases h with ⟨l,d⟩|⟨l,d⟩ <;> simp [Flow.active,tax,aux _ l d]

theorem followBase (p : Wave F r a φ) (v : Follows F r a z) : ¬Basic F z := by
  intro b;apply nonstage p.site.2.1
  rcases v.2.1 with d|d
  · rw [d];exact b.1
  rw [d];exact b.2

theorem transmit (p : Wave F r a φ) (q : Wave F r d ψ) (n : a ≠ d)
    (v : Follows F r a z ∨ Follows F r d z) :
    ¬Flow.active F (mix a d φ ψ) z.1 z.2 := by
  have eq (x) (l : x ∉ stage F) :
      mix a d φ ψ (place F x z.1) x = mix a d φ ψ z.1 x := by
    simp only [mix,dye,p.move,q.move,placedView x l]
  obtain ⟨k,s⟩ := simultaneous p q n
  rcases v with v|v
  · have h := eq _ (nonstage p.site.2.1)
    rw [v.2.2,k] at h
    rcases v.2.1 with b|b <;> rw [b] at h <;> simp [Flow.active,tax,←h]
  have h := eq _ (nonstage q.site.2.1)
  rw [v.2.2,s] at h
  rcases v.2.1 with b|b <;> rw [b] at h <;> simp [Flow.active,tax,←h]

theorem plusThree (p : Wave F r a φ) (q : Wave F r d ψ) (n : a ≠ d)
    (u : ∀ z ∈ arrivals F r, Basic F z) :
    Earns F r ((arrivals F r).length + 3) := by
  obtain ⟨g,h,α,β,k,l,ne,i,j⟩ := settle p q n
  obtain ⟨b,c,d,nd,v⟩ := enough k l ne i j
  refine ⟨_,mixLegal k l ne,?_⟩
  let L := [b,c,d]
  have dist : (arrivals F r ++ L).Nodup := by
    refine List.nodup_append.mpr ⟨(slotsDistinct p.ok).filter _,nd,?_⟩
    intro x m y w e
    subst y
    exact (v _ w).elim (fun t => followBase k t (u _ m)) (fun t => followBase l t (u _ m))
  have s : (arrivals F r ++ L).length ≤ loss F (atBlock r) (mix g h α β) := by
    apply subLen dist
    intro x m
    rcases List.mem_append.mp m with t|t
    · exact lossMem (List.mem_filter.mp t).1 (arrival.mp t).2.2.1 (suppress k l t)
    have a := (v _ t).elim And.left And.left
    exact lossMem (slot a.1 a.2.1) a.2.2 (transmit k l ne (v _ t))
  simpa [L] using s

theorem pair93 (p : Valid F) (e : arrivals F r = [a,b'])
    (x : Basic F a) (y : Basic F b')
    (n : signal F a ≠ signal F b') : 93 ≤ routedCost F := by
  have m : a ∈ arrivals F r := by simp [e]
  have ne : a ≠ b' := fun t => n (t ▸ rfl)
  obtain ⟨α,u⟩ := initial (r:=r) p (by simp [e]) n
  obtain ⟨β,w⟩ := initial (r:=r) p (a:=b') (b':=a) (by simp [e,or_comm]) (Ne.symm n)
  have r1 := plusThree u w ne (by simp [e,x,y])
  have t := hereEarns p (List.mem_filter.mp (affectedOf p m)).1 r1
  rw [e] at t;exact t

end
end MC.Cut.Strip.Ripple
