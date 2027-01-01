import PortalDemand
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
def Traffic (F : List Gate) (s u v : Nat) (X Y : Mask) :=
  options s u v ∧ ∃ ρ : Mask → Mask, Lin ρ ∧
    (∀ z, ρ z = 0 ↔ Portals.plane X Y z) ∧
    ∃ L : Word, L.Nodup ∧ L.length = 3 ∧ ∀ w ∈ L, splitUse F s ρ w ∧
      localTo (shared s u v) w ∧ w ∉ (0:Mask)::inputs ∧ ∀ z ∈ stage F, ρ z ≠ w

theorem mixedDemand (p : Valid F) (small : F.length ≤ 76) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (pair : arrivals F s = [a,d] ∨ arrivals F s = [d,a])
    (eq : signal F a = Y ^^^ Z) (st : signal F d ∈ stage F)
    (wn : ¬localTo 7 (signal F d))
    (us : u ∈ positions) (vs : v ∈ positions) (uv : u ≠ v)
    (ly : localTo u Y) (lz : localTo v Z) :
    ¬Portals.plane X (signal F d) (Y ^^^ Z) ∧
    (Portals.plane X (signal F d) Y ∨ Portals.plane X (signal F d) Z ∨
      Traffic F s u v X (signal F d)) := by
  have md : d ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have nd : signal F d ≠ 0 := (arrival.mp md).2.2.2
  obtain ⟨w,ws,lw⟩ := laneStage p st nd
  have no : w ≠ 7 := fun e => wn (e ▸ lw)
  obtain ⟨ρ,P,n,lin,x,y,ker,b,im,fix,cost⟩ := kernelPair p bx tn ws no lw st nd
  have kernel (z) : ρ z = 0 ↔ Portals.plane X (signal F d) z := by
    refine ⟨ker _,?_⟩
    intro j;rcases j with h|h|h|h <;> rw [h]
    · exact lin.zero
    · exact x
    · exact y
    rw [lin.linear,x,y];rfl
  have outside (j) (e : j ≠ s) (k) (m : k ∈ arrivals F j) : ρ (signal F k) = 0 := by
    rw [bx.imports k (((cov _ _ m).resolve_right e) ▸ m),x]
  have inside (k) (m : k ∈ arrivals F s) :
      ρ (signal F k) = 0 ∨ ρ (signal F k) = ρ Y ^^^ ρ Z := by
    have q : k = a ∨ k = d := by rcases pair with h|h <;> simpa [h,or_comm] using m
    rcases q with rfl|rfl
    · exact .inr (by rw [eq,lin.linear])
    exact .inl y
  have ne : ρ Y ≠ ρ Z := by
    intro e
    have zero (j) (k) (m : k ∈ arrivals F j) : ρ (signal F k) = 0 := by
      by_cases h : j = s
      · subst j;have := inside _ m;bv_decide
      exact outside _ h _ m
    obtain ⟨Q,ok,v⟩ := closed (N:=10) p lin b im fix zero (by omega)
    have := Bundle.cost88 ok;omega
  refine ⟨fun h => ne (by have e := (kernel _).mpr h;rw [lin.linear] at e;bv_decide),?_⟩
  by_cases ny : ρ Y = 0
  · exact .inl ((kernel _).mp ny)
  by_cases nz : ρ Z = 0
  · exact .inr (.inl ((kernel _).mp nz))
  have q : Gap F s u v Y Z ρ := ⟨p,lin,us,vs,uv,ly,lz,ny,nz,ne,inside,outside⟩
  have save : 2 ≤ (F.filter (freeMap F ρ)).length := by
    obtain ⟨g,h,gh,m,n⟩ := bandReaders p bx
    exact subLen (show [g,h].Nodup by simp [gh])
      (show [g,h] ⊆ F.filter (freeMap F ρ) by simp [ReaderCount.member m x,ReaderCount.member n x])
  obtain ⟨op,L,nd,len,c⟩ := q.demand small b im fix cost save
  refine .inr (.inr ⟨op,ρ,lin,kernel,L,nd,len,?_⟩)
  intro w m
  obtain ⟨use,l,notIn⟩ := c _ m
  exact ⟨use,l,fun h => notIn (inputTop b h),fun z h e => notIn (e ▸ im _ h)⟩

def Remnant (F : List Gate) (s : Nat) (X : Mask) :=
  ∃ a d : Spot, (arrivals F s = [a,d] ∨ arrivals F s = [d,a]) ∧
    signal F a ∉ stage F ∧ Basic F a ∧ signal F a = val a.2 ∧
    seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1 ∧
    signal F d ∈ stage F ∧ ¬Basic F d ∧ ¬localTo 7 (signal F d) ∧
    ¬Portals.plane X (signal F d) (val a.2) ∧
    ∃ u ∈ positions, ∃ v ∈ positions, u ≠ v ∧ localTo u a.2.1 ∧ localTo v a.2.2 ∧
      (Portals.plane X (signal F d) a.2.1 ∨ Portals.plane X (signal F d) a.2.2 ∨
       Traffic F s u v X (signal F d))

theorem residue (p : Valid F) (small : F.length ≤ 76) (bx : Fold.Band F r t X)
    (tn : t ≠ 7) (cov : ∀ j, ∀ a ∈ arrivals F j, j = r ∨ j = s)
    (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 4) (nl : ¬Drop.Light F s) :
    (∃ a ∈ arrivals F s, signal F a ∈ stage F ∧ localTo 7 (signal F a)) ∨ Remnant F s X := by
  by_cases se : ∃ a ∈ arrivals F s, signal F a ∈ stage F ∧ localTo 7 (signal F a)
  · exact .inl se
  right
  obtain ⟨a,d,pair,mix,ba,eq,h,k,st,nb,_⟩ := (narrow p small bx tn cov m cap nl).resolve_left se
  have md : d ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have ma : a ∈ arrivals F s := by rcases pair with h|h <;> simp [h]
  have no : ¬localTo 7 (signal F d) := fun v => se ⟨d,md,st,v⟩
  have ny : a.2.1 ≠ 0 := by
    intro z;apply mix;rw [eq,val,z,show (0:Mask) ^^^ a.2.2 = a.2.2 by bv_decide];exact ba.2
  have nz : a.2.2 ≠ 0 := by
    intro z;apply mix;rw [eq,val,z,show a.2.1 ^^^ (0:Mask) = a.2.1 by bv_decide];exact ba.1
  obtain ⟨u,us,ly⟩ := laneStage p ba.1 ny
  obtain ⟨v,vs,lz⟩ := laneStage p ba.2 nz
  have uv : u ≠ v := by
    intro e;subst v
    exact mix (localStage p ma us (by rw [eq,val];exact (Ripple.oneSpace u).add ly lz))
  obtain ⟨out,tail⟩ := mixedDemand (Y:=a.2.1) (Z:=a.2.2) p small bx tn cov pair eq st no us vs uv ly lz
  exact ⟨a,d,pair,mix,ba,eq,h,k,st,nb,no,out,u,us,v,vs,uv,ly,lz,tail⟩
end
end MC.Cut.Strip.Fold.Triad.PortalFour
