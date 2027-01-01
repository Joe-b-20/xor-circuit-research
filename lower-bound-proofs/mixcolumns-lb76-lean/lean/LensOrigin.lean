import LensForeign
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

variable {t : Nat} {h : Gate}

def block (i : Nat) := if dropHigh i then i-1 else i

theorem blockEq (d : dropHigh i) : block (i-1) = block i := by
  have r : i=1 ∨ i=4 := by simpa [dropHigh] using d
  rcases r with rfl|rfl <;> decide

theorem blockPlace (F : List Gate) (x) (i) : block (place F x i) = block i := by
  rw [place];split
  next h => exact blockEq h.1
  rfl

/-- Trace an outside bit back to a charged gate that imports it from
the stage. Every enlarged source set containing the traced signal
also contains that gate. -/
theorem origin (p : Valid F) (m : x ∈ wires F) (s : i ∈ positions) (a : awayAt i t)
    (u : usedAt F i x) (v : x ∉ stage F) (e : x.getLsbD t) :
    ∃ j h, entry F t j h ∧ (val h).getLsbD t ∧ block j = block i ∧
      ∀ k, x ∈ box (stage F) k F → val h ∈ box (stage F) k F := by
  let P := fun x : Mask => usedAt F i x → x ∉ stage F → x.getLsbD t →
    ∃ j h, entry F t j h ∧ (val h).getLsbD t ∧ block j = block i ∧
      ∀ k, x ∈ box (stage F) k F → val h ∈ box (stage F) k F
  suffices P x from this u v e
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ y _ _ n => (n ((stageInfo p.fr).1 y)).elim
  intro g b l r d n y
  obtain ⟨w,z⟩ := p.closed g b _ s d
  have ch := charged s d n
  have locked (k) (m : val g ∈ box (stage F) k F) :=
    sealBox p.fr (stageInfo p.fr).2.2.2.1 k g b m
  have o : g.1.getLsbD t ∨ g.2.getLsbD t := by
    rw [val,BitVec.getLsbD_xor] at y
    cases f : g.1.getLsbD t <;> cases q : g.2.getLsbD t <;> simp [f,q] at y ⊢
  rcases o with o|o
  · by_cases c : g.1 ∈ stage F
    · exact ⟨_,g,⟨b,ch,moved a,.inl ⟨c,o⟩⟩,y,blockPlace _ _ _,fun _ h => h⟩
    obtain ⟨j,h,eh,bh,eq,kh⟩ := l w c o
    exact ⟨j,h,eh,bh,eq,fun k h => kh _ (locked k h).1⟩
  by_cases c : g.2 ∈ stage F
  · exact ⟨_,g,⟨b,ch,moved a,.inr ⟨c,o⟩⟩,y,blockPlace _ _ _,fun _ h => h⟩
  obtain ⟨j,h,eh,bh,eq,kh⟩ := r z c o
  exact ⟨j,h,eh,bh,eq,fun k h => kh _ (locked k h).2⟩

theorem nonstage (u : i ∈ usesAt F g) : val g ∉ stage F := by
  intro v
  have a := (List.mem_filter.mp u).2
  simp [privateAt,(boxInfo _ _ _).1 v] at a

theorem startBit (p : Valid F) (s : 0 < repeats F) :
    ∃ t i g, entry F t i g ∧ (val g).getLsbD t := by
  obtain ⟨g,m,i,u,a⟩ := outside p s
  obtain ⟨t,v,e⟩ := getBit a
  obtain ⟨d,q⟩ := List.mem_filter.mp u
  obtain ⟨j,h,b,c,_⟩ := origin p (tailVal (List.mem_map_of_mem m)) d v
    (Bool.and_eq_true_iff.mp q).1 (nonstage u) e
  exact ⟨t,j,h,b,c⟩

theorem childPath {z : Mask} (b : Leads F x z) (n : x ≠ z) :
    ∃ g ∈ F, (x = g.1 ∨ x = g.2) ∧ Leads F (val g) z := by
  induction b with
  | here => exact (n rfl).elim
  | @via y g b m u ih =>
    by_cases e : x = y
    · subst y;exact ⟨g,m,u,.here⟩
    obtain ⟨q,d,r,s⟩ := ih e
    exact ⟨q,d,r,.via s m u⟩

theorem nextUse (p : Valid F) (e : entry F t i h) (v : (val h).getLsbD t) :
    ∃ j g, g ∈ F ∧ j ∈ usesAt F g ∧ awayAt j t ∧
      (val h = g.1 ∨ val h = g.2) ∧ block j = block i ∧ h ≠ g := by
  obtain ⟨m,u,a,_⟩ := e
  have n := nonstage u
  obtain ⟨s,b⟩ := List.mem_filter.mp u
  have q := (Bool.and_eq_true_iff.mp b).1
  have act : ∃ k ∈ positions, path F k (val h) ∧ awayAt k t ∧ block k = block i := by
    rcases of_decide_eq_true q with c|⟨d,c,l⟩
    · exact ⟨i,s,c,a,rfl⟩
    have d1 : dropHigh (i+1) := by rcases d with rfl|rfl <;> decide
    have d2 : window (i+1) = window i ||| stripe (i+1) := by
      rcases d with rfl|rfl <;> decide
    have e := congrArg (fun z : Mask => z.getLsbD t) (boxOut d1 l n)
    have f : (stripe (i+1)).getLsbD t = false := by simpa [v] using e
    exact ⟨i+1,by rcases d with rfl|rfl <;> decide,c,by
      unfold awayAt at *;rw [d2,BitVec.getLsbD_or,a,f];rfl,by rcases d with rfl|rfl <;> decide⟩
  obtain ⟨k,d,⟨y,b,r⟩,a,eq⟩ := act
  have ne : val h ≠ y := by intro e;subst y;have := offTarget d a b;rw [v] at this;contradiction
  obtain ⟨g,l,z,u⟩ := childPath r ne
  have o : val g ∉ stage F := by
    intro e
    obtain ⟨w,t⟩ := (stageInfo p.fr).2.2.2.1 g l e
    rcases z with z|z <;> rw [z] at n <;> contradiction
  refine ⟨_,g,l,charged d (decide_eq_true (.inl ⟨y,b,u⟩)) o,moved a,z,(blockPlace _ _ _).trans eq,?_⟩
  intro e;subst g
  have bad : ∀ G : List Gate, wellFormed G → Fresh G → h ∈ G → False := by
    intro G
    induction G with
    | nil => simp
    | cons g G ih =>
      intro w f m
      obtain ⟨⟨b,c⟩,r⟩ := wf_cons.mp w
      rcases List.mem_cons.mp m with rfl|m
      · apply f.1;rcases z with z|z <;> rw [z] <;> assumption
      exact ih r f.2 m
  exact bad F p.ok.1 p.fr m

end
end MC.Cut.Strip.Lens
