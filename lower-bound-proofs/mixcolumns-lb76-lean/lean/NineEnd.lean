import NinePairs
namespace MC.Rim
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dense
set_option maxHeartbeats 5500000
noncomputable section
open Classical
variable {gs F T : List Gate} {i j k x y : Mask} {W V Q : Word} {e a : Int}

theorem noBridge (c : Nine gs) (a : Box gs i) (b : Box gs j) (d : Box gs k)
    (t : Cover9 gs i j k x W) (m : y ∈ W) : ¬ Five.Link false gs x y := by
  rintro ⟨h,mh,mx,my⟩
  have u : x ∈ B gs h := linkMem.mpr ⟨(linkMem.mp t.left).1,mx⟩
  have v : y ∈ B gs h := linkMem.mpr ⟨(linkMem.mp (t.inThird m)).1,my⟩
  have ne : x ≠ y := fun p => t.outL y m (p ▸ t.left)
  have p : h ≠ i := fun p => t.outL _ m (p ▸ v)
  have q : h ≠ j := fun p => t.outR _ m (p ▸ v)
  have r : h ≠ k := fun p => t.third (p ▸ u)
  have eq : B gs h ⊆ [x,y] := by
    intro z mz
    rcases t.cover _ (linkMem.mp mz).1 with l|l|l
    · rw [unique9 c mh a.1 p mz l u t.left];simp
    · rw [unique9 c mh b.1 q mz l u t.right];simp
    rw [unique9 c mh d.1 r mz (t.inThird l) v (t.inThird m)];simp
  have nd : (B gs h).Nodup := ((evenND c.fr).filter _).filter _
  have l := subLen nd eq
  have o := subLen (xs:=[x,y]) (by simp [ne]) (ys:=B gs h) (by simp [u,v])
  simp only [List.length_cons,List.length_nil] at l o
  exact noPair c h mh (show (B gs h).length = 2 by omega)

theorem eraseGap (c : Nine gs) (a : Box gs i) (b : Box gs j) (d : Box gs k)
    (t : Cover9 gs i j k x W) (nd : Q.Nodup) (m : x ∈ Q) (s : W ⊆ Q) :
    4 + (holes false gs (Q.erase x)).length ≤ (holes false gs Q).length := by
  have u := remove nd m t.list s (fun z => t.outL _ z t.left) (fun _ v => noBridge c a b d t v)
  rw [t.two] at u;exact u

theorem belowErase (s : W ⊆ Q) (n : x ∉ W) : W ⊆ Q.erase x :=
  fun _ i => (List.mem_erase_of_ne (show _ ≠ x from fun e => n (e ▸ i))).mpr (s i)

theorem nineImpossible (c : Nine gs) : False := by
  have g := graph c
  obtain ⟨i,j,k,a,b,d,ij,ik,jk⟩ := boxes c
  obtain ⟨x,U,p⟩ := cover9 c a b d ij ik jk
  obtain ⟨y,V,q⟩ := cover9 c a d b ik ij (Ne.symm jk)
  obtain ⟨z,W,r⟩ := cover9 c b d a jk (Ne.symm ij) (Ne.symm ik)
  let Q := absent false gs
  have n : Q.Nodup := (evenND c.fr).filter _
  have len : Q.length = 9 := c.q
  have mx : x ∈ Q := (linkMem.mp p.left).1
  have my : y ∈ Q.erase x := (List.mem_erase_of_ne (show y ≠ x from
    fun e => p.third (e ▸ q.right))).mpr (linkMem.mp q.left).1
  have mz : z ∈ (Q.erase x).erase y := (List.mem_erase_of_ne (show z ≠ y from
    fun e => q.third (e ▸ r.left))).mpr ((List.mem_erase_of_ne (show z ≠ x from
    fun e => p.third (e ▸ r.right))).mpr (linkMem.mp r.left).1)
  have u := eraseGap c a b d p n mx (fun _ m => (linkMem.mp (p.inThird m)).1)
  have v := eraseGap c a d b q (n.erase x) my
    (belowErase (fun _ m => (linkMem.mp (q.inThird m)).1) (fun e => q.outL x e p.left))
  have w := eraseGap c b d a r ((n.erase x).erase y) mz
    (belowErase (belowErase (fun _ m => (linkMem.mp (r.inThird m)).1) (fun e => r.outL x e p.right))
      (fun e => r.outR y e q.right))
  let D := ((Q.erase x).erase y).erase z
  have l : D.length = 6 := by
    unfold D
    rw [List.length_erase_of_mem mz,List.length_erase_of_mem my,List.length_erase_of_mem mx,len]
  have nd : D.Nodup := ((n.erase x).erase y).erase z
  have s : D ⊆ absent false gs := fun _ i =>
    List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase i))
  have cap : (holes false gs Q).length = 12 := (tight c g).2.1
  have no : ¬ Five.Clique false gs D := by
    intro cl
    obtain ⟨h,m,o⟩ := Five.five_block c.ok.1 c.fr s nd cl (by omega)
    have a : D ⊆ missLinks false gs h := fun _ i => linkMem.mpr ⟨s i,o _ i⟩
    have b := subLen nd a
    have f := maxBlock c g m (by change (holes false gs Q).length ≤ 14;omega)
    unfold uCount at f;omega
  obtain ⟨J,h,f,i⟩ := Five.deficits c.ok.1 c.fr s nd no
  have t := subLen h (ys:=holes false gs D) (fun _ j => (holeMem nd).mpr (f _ j))
  unfold D at t
  omega

theorem ceiling (p : Stable F T e a) (n : F.length = 76) :
    X F ≤ score false F + 21 := by
  have k := (Ten.both p n).1
  exact Int.le_of_not_gt fun l => nineImpossible (rigid p n (by omega)).1
end
#print axioms MC.Rim.ceiling
end MC.Rim
