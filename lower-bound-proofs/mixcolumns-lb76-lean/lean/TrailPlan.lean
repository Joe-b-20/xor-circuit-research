import TrailCount
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

def key (c : Point) := seeAt c.i (val c.v)
def offset (c : Point) (i : Nat) := if block i = block c.i then key c else 0
def image (c : Point) (i : Nat) := shift c.t (offset c i) i

def early (F : List Gate) (c : Point) (j : Nat) := sliced F j (front F c j)
def stock0 (F : List Gate) (c : Point) :=
  (early F c c.i).map val ++ Bundle.supply (Lens.plan F) c.i

def bridgeSet (F : List Gate) (c : Point) :=
  (ends F c).filter fun a => decide (a ≠ tip c ∧ seeAt c.i (val a.2) ∈ stock0 F c)
def bridges (F : List Gate) (c : Point) (i : Nat) : List Gate :=
  if i = c.i then (bridgeSet F c).map (fun a => (seeAt c.i (val a.2),key c)) else []
def start (F : List Gate) (c : Point) (i : Nat) :=
  bridges F c i ++ early F c i

def needed (F : List Gate) (c : Point) (i : Nat) (g : Gate) :=
  image c i g.1 != 0 && image c i g.2 != 0 && image c i (val g) != 0 &&
  !(stage F).contains (image c i (val g))
def finish (F : List Gate) (c : Point) (i : Nat) (L : List Gate) : List Gate :=
  (L.filter fun g => privateAt F i g && needed F c i g).map
    (fun g => (image c i g.1,image c i g.2))

def build (F : List Gate) (c : Point) : Bundle.Plan :=
  ⟨F,fun i => finish F c i (back F c i) ++ start F c i⟩
def init (F : List Gate) (c : Point) (i : Nat) :=
  (start F c i).map val ++ Bundle.supply (build F c) i

theorem prior (F : List Gate) (c : Point) (l : i < c.i) :
    (build F c).run i = (Lens.plan F).run i := by
  simp [build,finish,back,start,bridges,early,front,l,Nat.ne_of_lt l,Lens.plan]

theorem oldSupply (F : List Gate) (c : Point) (l : i ≤ c.i) :
    Bundle.supply (build F c) i = Bundle.supply (Lens.plan F) i := by
  by_cases d : dropHigh i
  · have a : i=1 ∨ i=4 := by simpa [dropHigh] using d
    have h := prior F c (show i-1 < c.i by omega)
    simp only [Bundle.supply,Bundle.carry,Bundle.direct,h];rfl
  rw [Bundle.plain _ d,Bundle.plain _ d];rfl

theorem atCut (F : List Gate) (c : Point) :
    init F c c.i = (bridges F c c.i).map val ++ stock0 F c := by
  rw [init,start,List.map_append,List.append_assoc,oldSupply _ _ (Nat.le_refl _)];rfl

theorem Good.key0 (q : Good F c) : key c ∈ stock0 F c := by
  have m : c.v ∈ front F c c.i := q.tipEarly.1
  exact (Lens.run q.ok q.pos (Lens.support q.ok q.pos) (q.dom _).2.1 (q.wf _)).2 _
    (tailVal (List.mem_map_of_mem m)) (used q.mark.2.1)

theorem together {I : Word} (l : ∀ g ∈ G, g.1 ∈ I ∧ g.2 ∈ I) :
    containsAll I G := by
  induction G with
  | nil => trivial
  | cons g G ih =>
    obtain ⟨a,b⟩ := l g List.mem_cons_self
    exact ⟨List.mem_append_right _ a,List.mem_append_right _ b,
      ih (fun _ m => l _ (List.mem_cons_of_mem _ m))⟩

theorem Good.startReady (q : Good F c) (s : i ∈ positions) :
    containsAll (Bundle.supply (build F c) i) (start F c i) := by
  by_cases l : i ≤ c.i
  · rw [oldSupply F c l]
    apply Supply.appendRun (Lens.run q.ok s (Lens.support q.ok s) (q.dom i).2.1 (q.wf i)).1
    apply together
    intro g m
    rw [bridges] at m
    split at m
    next h =>
      subst i
      obtain ⟨a,v,rfl⟩ := List.mem_map.mp m
      exact ⟨(of_decide_eq_true (List.mem_filter.mp v).2).2,q.key0⟩
    contradiction
  have z : start F c i = [] := by
    simp [start,bridges,early,front,show ¬i<c.i by omega,show i≠c.i by omega,sliced]
  rw [z];trivial

theorem initSub (F : List Gate) (c : Point) (i : Nat) :
    init F c i ⊆ Bundle.stock (build F c) i := by
  intro x m
  change x ∈ (finish F c i (back F c i) ++ start F c i).map val ++ _
  rw [List.map_append,List.append_assoc]
  exact List.mem_append_right _ m

theorem zeroInit (F : List Gate) (c : Point) (i : Nat) : (0:Mask) ∈ init F c i :=
  List.mem_append_right _ List.mem_cons_self

theorem baseInit (m : x ∈ stage F) (c : Point) (i : Nat) : x ∈ init F c i :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ m))

theorem crossImage (e : a ∈ ends F c) (v : val a.2 = x)
    (m : seeAt c.i x ∈ stock0 F c) (b : (rest c.i x).getLsbD c.t) :
    image c c.i x ∈ init F c c.i := by
  subst x
  by_cases z : a = tip c
  · subst a
    have y : image c c.i (val (tip c).2) = 0 := by
      rw [image,Flow.shift,if_pos b,offset,if_pos rfl];simp [key,tip]
    rw [y];exact zeroInit _ _ _
  have n : a ∈ bridgeSet F c := List.mem_filter.mpr ⟨e,decide_eq_true ⟨z,m⟩⟩
  rw [atCut,bridges,if_pos rfl]
  apply List.mem_append_left
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem n,by rw [image,Flow.shift,if_pos b,offset,if_pos rfl];rfl⟩

end
end MC.Cut.Strip.Trail
