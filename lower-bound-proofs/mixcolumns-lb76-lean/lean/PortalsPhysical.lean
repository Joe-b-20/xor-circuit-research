import PortalsPlan
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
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

theorem spotMem (m : a ∈ Lens.slots F) : a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 := by
  obtain ⟨i,s,k⟩ := List.mem_flatMap.mp m
  obtain ⟨g,w,v⟩ := List.mem_map.mp k
  obtain rfl := v
  exact ⟨(List.mem_filter.mp w).1,List.mem_filter.mpr ⟨s,(List.mem_filter.mp w).2⟩⟩

def chosen (F : List Gate) (r s t : Nat) (a : Spot) :=
  dark r s t a.1 || alone F r s t a.1 a.2

theorem Profile.single (q : Profile F r s t D)
    (m : a ∈ (Lens.slots F).filter (chosen F r s t))
    (n : d ∈ (Lens.slots F).filter (chosen F r s t))
    (e : a.2 = d.2) : a = d := by
  obtain ⟨v,y⟩ := List.mem_filter.mp m
  obtain ⟨b,z⟩ := List.mem_filter.mp n
  obtain ⟨h,u⟩ := spotMem v
  have k := (spotMem b).2;rw [←e] at k
  apply Prod.ext _ e
  apply Classical.byContradiction;intro ne
  have l : dark r s t a.1 ≠ dark r s t d.1 := by
    rcases Nat.lt_or_gt_of_ne ne with l|l
    · exact q.opposed h u k l
    exact Ne.symm (q.opposed h k u l)
  have c : claimed F r s t a.2 := by
    by_cases t' : dark r s t a.1
    · exact List.any_eq_true.mpr ⟨a.1,u,t'⟩
    exact List.any_eq_true.mpr ⟨d.1,k,by cases x : dark r s t d.1 <;> simp [x,t'] at *⟩
  simp [chosen,alone,c,←e] at y z
  exact l (y.trans z.symm)

theorem Profile.count (q : Profile F r s t D) :
    kept F + spent F (active F (shade r s t)) + spent F (alone F r s t) +
      (arrivals F r).length ≤ F.length := by
  let first := (Lens.slots F).filter fun a => dark r s t a.1
  let L := (Lens.slots F).filter (chosen F r s t)
  have k : kept F + L.length ≤ F.length := by
    have y : (L.map Prod.snd).Nodup := injMapND ((slotsDistinct q.ok).filter _)
      (fun _ m _ n e => q.single m n e)
    have h : ((F.filter fun g => (stage F).contains (val g)) ++ L.map Prod.snd).Nodup := by
      refine List.nodup_append.mpr ⟨(gatesND q.ok.fr).filter _,y,?_⟩
      intro g m h b e
      obtain ⟨a,v,rfl⟩ := List.mem_map.mp b
      subst g
      exact nonstage (spotMem (List.mem_filter.mp v).1).2
        (List.contains_iff_mem.mp (List.mem_filter.mp m).2)
    have w := subLen h (ys:=F) (by
      intro g m
      rcases List.mem_append.mp m with m|m
      · exact (List.mem_filter.mp m).1
      obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
      exact (spotMem (List.mem_filter.mp b).1).1)
    rw [List.length_append,List.length_map] at w;exact w
  have v : first.length + spent F (alone F r s t) ≤ L.length := by
    apply MC.Cut.disjoint
    · exact fun _ m => Bool.or_eq_true_iff.mpr (.inl m)
    · exact fun _ m => Bool.or_eq_true_iff.mpr (.inr m)
    intro a m n;simp [alone,m] at n
  let R := (Lens.slots F).filter fun a => active F (shade r s t) a.1 a.2
  have h : (R ++ arrivals F r).Nodup := by
    refine List.nodup_append.mpr ⟨(slotsDistinct q.ok).filter _,(slotsDistinct q.ok).filter _,?_⟩
    intro a m d n e;subst d
    obtain ⟨g,h,_,w⟩ := arrival.mp n
    obtain ⟨t',y⟩ := bitOf w
    have c := (List.mem_filter.mp m).2
    rw [Flow.active,q.shadeTax (q.arrivalDark n)] at c
    have z : ¬active F seeAt a.1 a.2 := by
      rw [activeView];simp [lostEntry q.ok ((portBit q.ok g h).mp y)]
    exact z c
  have f : R.length + (arrivals F r).length ≤ first.length := by
    rw [←List.length_append]
    apply subLen h
    intro a m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨k,y⟩ := List.mem_filter.mp m
      refine List.mem_filter.mpr ⟨k,?_⟩
      apply Classical.byContradiction;intro n
      simp [Flow.active,tax,shade,n] at y
    exact List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,q.arrivalDark m⟩
  change spent F (active F (shade r s t)) + _ ≤ _ at f
  omega

theorem Profile.physical (q : Profile F r s t D) :
    88 + (arrivals F r).length ≤ F.length + total F r s t := by
  have := q.count;have := q.price;omega

end
end MC.Cut.Strip.Portals
