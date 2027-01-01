import PortalsSpace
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

variable {z B : Mask} {e : Spot}
def threeSpace (x y z a : Mask) := plane x y a ∨ plane x y (a ^^^ z)

theorem sep3 (h : ¬threeSpace y z B x) :
    ∃ f : TestBit, Linear f ∧ f x ∧ f y = false ∧ f z = false ∧ f B = false := by
  have aux {a} (h : ¬plane y z a) : ∃ f : TestBit, Linear f ∧ f a ∧ f y = false ∧ f z = false :=
    outsideSpan (fun w => h (.inl w)) (fun w => h (.inr (.inl w)))
      (fun w => h (.inr (.inr (.inl w)))) (fun w => h (.inr (.inr (.inr w))))
  obtain ⟨f,l,p,u,v⟩ := aux (a:=x) (fun w => h (.inl w))
  by_cases k : f B
  · obtain ⟨g,q,m,n,o⟩ := aux (a:=x ^^^ B) (fun w => h (.inr w))
    rw [q.add] at m
    by_cases d : g x
    · exact ⟨g,q,d,n,o,by simpa [d] using m⟩
    have r : g B := by simpa [d] using m
    exact ⟨_,l.plus q,by simp [Echo.plus,p,d],by simp [Echo.plus,u,n],
      by simp [Echo.plus,v,o],by simp [Echo.plus,k,r]⟩
  exact ⟨_,l,p,u,v,Bool.eq_false_iff.mpr k⟩

theorem forced4 (p : Valid F) (n : ¬Isolates F r) (m : a ∈ arrivals F r)
    (l : ∀ k ∈ arrivals F r, k = a ∨ k = b' ∨ k = d ∨ k = e) :
    threeSpace (signal F b') (signal F d) (signal F e) (signal F a) := by
  apply Classical.byContradiction;intro h
  obtain ⟨f,t,y,v,w,z⟩ := sep3 h
  apply n;apply isolated p t m y
  intro k u g
  rcases l k u with h|rfl|rfl|rfl
  · exact h
  · rw [v] at g;contradiction
  · rw [w] at g;contradiction
  rw [z] at g;contradiction

def twice (v x y z B : Mask) :=
  (v = x ∧ (v = y ∨ v = z ∨ v = B)) ∨ (v = y ∧ (v = z ∨ v = B)) ∨ (v = z ∧ v = B)

theorem fourAlgebra (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0) (d : B ≠ 0)
    (h : threeSpace y z B x) (i : threeSpace x z B y)
    (j : threeSpace x y B z) (k : threeSpace x y z B) :
    x ^^^ y ^^^ z ^^^ B = 0 ∨ twice (x ^^^ y ^^^ z ^^^ B) x y z B := by
  unfold threeSpace plane at *
  unfold Portals.twice
  bv_decide

theorem fourLaw (p : Valid F) (n : ¬Isolates F r)
    (v : arrivals F r = [a,b',d,e]) :
    signal F a ^^^ signal F b' ^^^ signal F d ^^^ signal F e = 0 ∨
    twice (signal F a ^^^ signal F b' ^^^ signal F d ^^^ signal F e)
      (signal F a) (signal F b') (signal F d) (signal F e) := by
  have h (k) (m : k ∈ arrivals F r) : signal F k ≠ 0 := (arrival.mp m).2.2.2
  refine fourAlgebra (h _ (by simp [v])) (h _ (by simp [v])) (h _ (by simp [v]))
    (h _ (by simp [v])) ?_ ?_ ?_ ?_
  all_goals
    apply forced4 p n (by simp [v])
    intro k m
    simp [v] at m
    grind

end
end MC.Cut.Strip.Portals
