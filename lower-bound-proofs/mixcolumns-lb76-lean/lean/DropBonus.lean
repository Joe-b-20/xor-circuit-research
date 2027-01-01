import DropDeliver
import SevenExtra
import DropMixed7
import DropFive
import DropPrev
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

theorem Setting.bonusCost (q : Setting F id s 7) (b : Build [] P) (a : Images F P id)
    (e : Edge F id s 7 P) (mg : g ∈ F) (n : val g ∉ stage F) (nm : ¬Mixed F id s 7 g)
    (only : ∀ i, Active F id (val g) i → block i = s ∧ seeAt i (val g) = val g)
    (ready : erase 7 (val g) ∈ top P) :
    ∃ Q, Build [] Q ∧ Trimmed Q id s 7 ∧
      Bundle.totalCost Q + (mix F id s 7).length + 1 + kept F ≤ Bundle.totalCost P + F.length := by
  by_cases free : freeMap F id g
  · obtain ⟨Q,c,_,h,cost⟩ := q.trimCost b a e
    have pos := List.length_pos_of_mem (show g ∈ F.filter (freeMap F id) from
      List.mem_filter.mpr ⟨mg,free⟩)
    exact ⟨Q,c,h,by omega⟩
  let E := fun h => decide (h = g)
  have extra : Already F id (ask F id s 7) (img id s 7 true) (saved F id s 7 true) E P := by
    intro h _ f
    have eq : h = g := of_decide_eq_true f
    subst h
    refine ⟨by simp [saved,free,nm],n,?_,?_⟩
    · intro i u
      obtain ⟨z,y⟩ := only i u.1
      simp only [img,trim,id_eq,z,y,↓reduceIte]
      exact here _ _ ready
    intro i j u v ne
    exact (ne ((only i u.1).1.trans (only j v.1).1.symm)).elim
  obtain ⟨Q,c,_,h,cost⟩ := q.getTrim b a e extra
  rw [savings q] at cost
  have pos := List.length_pos_of_mem (show g ∈ F.filter E from
    List.mem_filter.mpr ⟨mg,by simp [E]⟩)
  exact ⟨Q,c,h,by omega⟩

open Seven
theorem sevenEdge (q : Twin F r s u v X Y Z) (ek : k = shared s u v)
    (inc : stage F ⊆ top P) (left : targets F r 7 ⊆ top P) : Edge F id s k P := by
  have move (i) (a : i ∈ positions) (e : block i = r) (x) (m : x ∈ wires F)
      (n : x ∉ stage F) (h : usedAt F i x) :
      seeAt i (id x) = id (erase 7 x) ∧ (seeAt i (id x) = id x ↔ erase 7 x = x) := by
    simp only [id_eq,q.dist.mask a e m n h,iff_self, and_self]
  intro g mg ng i a x side n ac ne
  by_cases e : block i = r
  · exact .inl (endEdge q.dist q.main.nf move (fun _ m => left m) mg ng a e side n ac ne)
  obtain ⟨l,r1⟩ := parents q.ok mg
  obtain ⟨u1,u2⟩ := q.ok.closed _ mg _ a.1 a.2.1
  have m : x ∈ wires F := by rcases side with rfl|rfl <;> assumption
  have h : usedAt F i x := by rcases side with rfl|rfl <;> assumption
  have c := ((q.rest a.1 m n h ne).resolve_left (fun d => e d.1)).1
  by_cases non : seeAt i (id x) ∈ (0:Mask)::stage F
  · rcases List.mem_cons.mp non with z|z
    · exact .inl (z.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self))
    exact .inl (inc z)
  rw [ek]
  exact .inr ⟨c,(q.right ⟨_,a.1,c,_,m,n,h,ac,ne,rfl⟩ non).2.2.1⟩

theorem noExc (op : options s u v) (ek : k = shared s u v) : Exceptions P id s k := by
  intro i d e x m h
  have n : erase k x ≠ 0 := (uniqueRest _ (eligible op ek) i d e x m).1
  change localTo k x at h
  apply False.elim;apply n;unfold localTo at h;unfold erase;bv_decide

theorem buyMixThree (q : Setting F id s 4) (b : Build [] P) (low : (mix F id s 4).length ≤ 3) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Covered F id s 4 Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 5 := by
  obtain ⟨Q,c,inc,h,v⟩ := buyThree b ((mix F id s 4).map (wanted F id s 4))
    (by rw [List.length_map];exact low)
  refine ⟨Q,c,inc,?_,v⟩
  intro g m n i u e j t x d nx kx
  by_cases z : seeAt i (id x) = 0
  · rw [z];exact List.mem_cons_self
  have y : g ∈ mix F id s 4 := List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,i,u,e,j,t,x,d,nx,kx,z⟩⟩
  have r : request F id s 4 g (seeAt i (id x)) := ⟨i,u,e,j,t,x,d,nx,kx,z,rfl⟩
  exact h _ (List.mem_map.mpr ⟨g,y,wantedEq q.ok q.lin q.al m r⟩) kx

end
end MC.Cut.Strip.Fold.Triad.Drop
