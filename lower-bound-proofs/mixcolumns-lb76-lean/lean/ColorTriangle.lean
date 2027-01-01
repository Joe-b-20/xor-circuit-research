import ColorFunding
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 2200000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h e x : Mask} {L : Word}

def slack (t : Bool) (gs : List Gate) : Int :=
  Y gs + HH t gs + stat t gs dark + (bills t gs).length - needBits t

def classOf (t : Bool) (gs : List Gate) (h : Mask) (L : Word) (c : Mask) :=
  (missLinks t gs h).filter fun e => (sums L).contains (c ^^^ request t gs h e)
def meetings (t : Bool) (gs : List Gate) (h x : Mask) :=
  (missLinks t gs h).filter fun e => decide (Five.Link t gs x e)

theorem triangle (m : e ∈ meetings t gs h x) (mx : x ∈ absent t gs)
    (out : ¬ Touch gs (core t) h x)
    (rest : ∀ j ∈ helpers t gs, j ≠ h → Covers t gs L j) :
    e ∈ classOf t gs h L (ink t (h ^^^ x) ^^^ paint t gs x) := by
  obtain ⟨i,f⟩ := List.mem_filter.mp m
  obtain ⟨a,ma,g,_,p⟩ := (linkMem.mp i).2
  obtain ⟨j,mj,u,v⟩ := (of_decide_eq_true f : Five.Link t gs x e)
  obtain ⟨c,k⟩ := rest j mj (by rintro rfl;exact out u)
  have one := k x (linkMem.mpr ⟨mx,u⟩)
  have two := k e (linkMem.mpr ⟨(linkMem.mp i).1,v⟩)
  obtain ⟨b,mb,_,_,q⟩ := u
  obtain ⟨d,md,_,_,r⟩ := v
  have ae := eqn_xor (p.trans (.swap _ _ _))
  have bx := eqn_xor (q.trans (.swap _ _ _))
  have de := eqn_xor (r.trans (.swap _ _ _))
  have law : ink t (h ^^^ x) = ink t a ^^^ (ink t b ^^^ ink t d) := by
    have z := (facts t).2.2.2.2
    rw [show h ^^^ x = a ^^^ (b ^^^ d) by bv_decide]
    simp only [ink,(z _ ma).2 _ (in_pairs mb md),(z _ mb).1 _ md,projAdd]
  refine List.mem_filter.mpr ⟨i,List.contains_iff_mem.mpr ?_⟩
  rw [request,← ae,law]
  rw [request,← bx] at one
  rw [request,← de] at two
  rw [show ink t a ^^^ (ink t b ^^^ ink t d) ^^^ paint t gs x ^^^
      (ink t a ^^^ paint t gs e) = (c ^^^ (ink t b ^^^ paint t gs x)) ^^^
      (c ^^^ (ink t d ^^^ paint t gs e)) by bv_decide]
  exact add one two

structure Split (t : Bool) (gs : List Gate) (h : Mask) (L : Word) : Prop where
  bound : ∀ c, ((classOf t gs h L c).length : Int) ≤ slack t gs + 1
  see : ∀ x ∈ absent t gs, ¬ Touch gs (core t) h x →
    meetings t gs h x ⊆ classOf t gs h L (ink t (h ^^^ x) ^^^ paint t gs x)

theorem split (ok : Run t gs) (fr : Fresh gs) (m : h ∈ helpers t gs)
    (s : Strict t gs) (z : rCount t gs h = 0) :
    ∃ L, Split t gs h L := by
  obtain ⟨L,k,n,p⟩ := exceptOne fr m s z
  refine ⟨L,?_,fun x mx out _ i => triangle i mx out p⟩
  intro c
  let f := fun e => (sums L).contains (c ^^^ request t gs h e)
  let V := (missLinks t gs h).filter fun e => !f e
  let K := V.map fun e => c ^^^ request t gs h e
  have save := size (t:=t) (L:=L ++ K) ok (fun _ i => appL L K (k i)) (by
    intro j mj _
    by_cases r : j = h
    · subst j
      refine ⟨c,?_⟩
      intro e me
      by_cases b : f e = true
      · exact appL L K (List.contains_iff_mem.mp b)
      have v : e ∈ V := List.mem_filter.mpr ⟨me,by simp [b]⟩
      exact appR L K (memberSum (List.mem_map.mpr ⟨e,v,rfl⟩))
    exact (p j mj r).more (appL L K))
  have l : (classOf t gs h L c).length + K.length = uCount t gs h := by
    rw [show K.length = V.length from List.length_map _]
    exact Five.splitLength (missLinks t gs h) f
  rw [List.length_append] at save
  unfold slack;omega

theorem overlap {a b : Mask} (u : e ∈ classOf t gs h L a)
    (v : e ∈ classOf t gs h L b) : classOf t gs h L a ⊆ classOf t gs h L b := by
  have i := List.contains_iff_mem.mp (List.mem_filter.mp u).2
  have j := List.contains_iff_mem.mp (List.mem_filter.mp v).2
  intro y my
  obtain ⟨w,k⟩ := List.mem_filter.mp my
  refine List.mem_filter.mpr ⟨w,List.contains_iff_mem.mpr ?_⟩
  rw [show b ^^^ request t gs h y = (a ^^^ request t gs h e) ^^^ (b ^^^ request t gs h e)
      ^^^ (a ^^^ request t gs h y) by bv_decide]
  exact add (add i j) (List.contains_iff_mem.mp k)
end
end MC.Dense
