import FiveClique
namespace MC.Five
open MC.Short MC.Sharing MC.Reverse
open Classical
set_option maxHeartbeats 2000000
attribute [local irreducible] core helpers absent

variable {t : Bool} {gs : List Gate} {Q W : Word} {a b : Mask}

def Hole (t : Bool) (gs : List Gate) (Q : Word) (p : Mask × Mask) : Prop :=
  p.1 ∈ Q ∧ p.2 ∈ Q ∧ p.1 ≠ p.2 ∧ ¬ Link t gs p.1 p.2

theorem splitLength (Q : Word) (f : Mask → Bool) :
    (Q.filter f).length + (Q.filter (fun x => !f x)).length = Q.length := by
  induction Q with
  | nil => rfl
  | cons a Q ih =>
    cases e : f a <;> simp only [List.filter_cons,e,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

theorem spokes (ma : a ∈ Q) (n : W.Nodup) (ne : a ∉ W) (sub : W ⊆ Q)
    (no : ∀ b ∈ W, ¬ Link t gs a b) :
    ∃ L : List (Mask × Mask), L.Nodup ∧ (∀ p ∈ L, Hole t gs Q p) ∧ L.length = 2*W.length := by
  refine ⟨(W.map fun b => (a,b)) ++ (W.map fun b => (b,a)),?_,?_,by simp;omega⟩
  · refine List.nodup_append.mpr ⟨n.map _ (fun x y h r => h (Prod.mk.inj r).2),
      n.map _ (fun x y h r => h (Prod.mk.inj r).1),?_⟩
    intro p i q j eq
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp i
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp j
    exact ne ((Prod.mk.inj eq).2 ▸ m)
  intro p i
  rcases List.mem_append.mp i with i|i
  · obtain ⟨b,m,rfl⟩ := List.mem_map.mp i
    exact ⟨ma,sub m,fun e => ne ((show b = a from e.symm) ▸ m),no b m⟩
  obtain ⟨b,m,rfl⟩ := List.mem_map.mp i
  exact ⟨sub m,ma,fun e => ne ((show b = a from e) ▸ m),fun u => no b m u.sym⟩

theorem gap (no : ¬ Clique t gs Q) : ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ ¬ Link t gs a b := by
  apply Classical.byContradiction
  exact fun h => no fun a b ma mb ne => Classical.byContradiction fun v => h ⟨a,ma,b,mb,ne,v⟩

/-- If a pair is absent in the link graph, at least q−4 unordered pairs are absent.
Delete an endpoint until the remaining graph is complete. -/
theorem deficits {Q : Word} (wf : wellFormed gs) (fr : Fresh gs) (s : Q ⊆ absent t gs)
    (nd : Q.Nodup) (no : ¬ Clique t gs Q) :
    ∃ L : List (Mask × Mask), L.Nodup ∧ (∀ p ∈ L, Hole t gs Q p) ∧ 2*(Q.length-4) ≤ L.length := by
  obtain ⟨a,ma,b,mb,ne,j⟩ := gap no
  have len := List.length_erase_of_mem ma
  have nx : a ∉ Q.erase a := nd.not_mem_erase
  have sub : Q.erase a ⊆ absent t gs := fun _ i => s (List.mem_of_mem_erase i)
  have ha : Hole t gs Q (a,b) := ⟨ma,mb,ne,j⟩
  have hb : Hole t gs Q (b,a) := ⟨mb,ma,Ne.symm ne,fun v => j v.sym⟩
  by_cases little : Q.length ≤ 5
  · refine ⟨[(a,b),(b,a)],by simp [ne],?_,by simp;omega⟩
    intro p i
    simp at i
    rcases i with rfl|rfl
    · exact ha
    exact hb
  by_cases k : Clique t gs (Q.erase a)
  · obtain ⟨h,m,all⟩ := five_block wf fr sub (nd.erase a) k (by omega)
    have out : ¬Touch gs (core t) h a :=
      fun x => j ⟨h,m,x,all b ((List.mem_erase_of_ne (Ne.symm ne)).mpr mb)⟩
    let f := fun x => decide (Link t gs a x)
    have low : ((Q.erase a).filter f).length ≤ 3 :=
      atMostThree wf fr m (s ma) out ((nd.erase a).filter f) (fun _ i => sub (List.mem_filter.mp i).1)
        (fun b i => all b (List.mem_filter.mp i).1) (fun b i => of_decide_eq_true (List.mem_filter.mp i).2)
    have k := splitLength (Q.erase a) f
    obtain ⟨L,d,l,e⟩ := spokes (t:=t) (gs:=gs) ma ((nd.erase a).filter (fun x => !f x))
      (fun i => nx (List.mem_filter.mp i).1)
      (fun _ i => List.mem_of_mem_erase (List.mem_filter.mp i).1)
      (fun _ i => by have := (List.mem_filter.mp i).2;simpa [f] using this)
    exact ⟨L,d,l,by omega⟩
  obtain ⟨L,d,l,e⟩ := deficits wf fr sub (nd.erase a) k
  refine ⟨(a,b)::(b,a)::L,?_,?_,by simp only [List.length_cons];omega⟩
  · refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨fun i => nx (l _ i).2.1,d⟩⟩
    intro i
    rcases List.mem_cons.mp i with eq|i
    · exact ne (Prod.mk.inj eq).1
    exact nx (l _ i).1
  intro p i
  rcases List.mem_cons.mp i with rfl|i
  · exact ha
  rcases List.mem_cons.mp i with rfl|i
  · exact hb
  obtain ⟨x,y,z⟩ := l p i
  exact ⟨List.mem_of_mem_erase x,List.mem_of_mem_erase y,z⟩
termination_by Q.length
decreasing_by omega

#print axioms MC.Five.deficits
end MC.Five
