import SupplyBound
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {A B : Board} {I : Word} {G E : List Gate} {j : Nat} {a b c : V}
def even (x : Nib) := !(x.getLsbD 0 ^^ x.getLsbD 1 ^^ x.getLsbD 2 ^^ x.getLsbD 3)
def basic (I : Word) := (∀ x ∈ I, Pure x) ∧
  ∀ i ∈ [3,11,19,27], ∀ x ∈ I, x.getLsbD i → x = unit i
def small (I : Word) (j : Nat) := Right.narrow (book j I)
def cleanSource (I : Word) (j : Nat) := ∀ x ∈ I, even (nib j x)

theorem cap (s : small I j) (p : cleanSource I j) (u : j ∈ positions)
    (a : primary B ⊆ I) (nd : (primary B).Nodup) (w : basic I) :
    (labelsAt B j).length ≤ 3 := by
  have k := distinct (j:=0) u nd (fun _ m => w.1 _ (a m))
  have y : ((tile j 0 B).map Prod.fst) ⊆
      Right.evenList.filter (fun x => decide (inside x (book j I))) := by
    intro v m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    have n := nonzero _ _ _ _ h
    obtain ⟨q,o,rfl⟩ := List.mem_map.mp h
    have s := a (List.mem_map_of_mem (f:=Prod.fst) (List.mem_filter.mp o).1)
    have e : ∀ v : Nib, even v → v ≠ 0 → v ∈ Right.evenList := by native_decide
    exact List.mem_filter.mpr ⟨e _ (p _ s) n,decide_eq_true (booked j s)⟩
  have l := Nat.le_trans (subLen k y) s
  simpa only [tile,labelsAt,List.length_map] using l

theorem coreBound (w : containsAll I G) (y : primary A ⊆ G.map val ++ I)
    (z : pattern A) (init : (side A).map down ⊆ raw a b c) (ok : ok3 top a b c)
    (size : A.length = 7) (pure : basic I)
    (hi : small I 7) (lo : small I 2) (a1 : cleanSource I 7) (a2 : cleanSource I 2) :
    16 ≤ G.length := by
  obtain ⟨B,E,f,nd,l⟩ := factor w y
  have k := room f nd z init ok pure.2 (cap hi a1 (by decide) f.src nd pure)
    (cap lo a2 (by decide) f.src nd pure)
  omega

def point (x : Mask) := Twelve.pack (Joint.image x)
def valid (x : Mask) := even (nib 7 x) ∧ nib 2 x = 0
def basis (x y z : Mask) := Right.base3 (point x) (point y) (point z) ∧ valid x ∧ valid y ∧ valid z

def dot3 (x y z a b c : V) (i : Nat) :=
  (if x.getLsbD i then a else 0) ^^^ (if y.getLsbD i then b else 0) ^^^ (if z.getLsbD i then c else 0)
def dualTag (x y z a b c : V) :=
  dot3 x y z a b c 0 == 16 && dot3 x y z a b c 1 == 48 &&
  dot3 x y z a b c 2 == 96 && dot3 x y z a b c 3 == 64

def highs : List V := [16,32,48,64,80,96,112]
def matchTags (x y z : V) :=
  highs.any fun a => highs.any fun b => highs.any fun c =>
   (ok3 top a b c || ok3 top a c b || ok3 top b a c || ok3 top b c a ||
     ok3 top c a b || ok3 top c b a) && dualTag x y z a b c

theorem tags : ∀ x y z : V, Right.base3 x y z → matchTags x y z := by native_decide

def seven (x y z : Mask) (a b c : V) : Board :=
  [(row 3,1),(row 11,2),(row 19,4),(row 27,8),(x,a.zeroExtend 32),(y,b.zeroExtend 32),(z,c.zeroExtend 32)]

theorem recover {x y z : Mask} (h : basis x y z) (k : dualTag (point x) (point y) (point z) a b c) :
    pattern (seven x y z a b c) := by
  have eq : (row 3,row 11,row 19,row 27) =
    (0x08088c84#32,0x088c8408#32,0x8c840808#32,0x8408088c#32) := by decide
  obtain ⟨r,s,t,u⟩ := Prod.mk.inj eq |>.imp_right Prod.mk.inj |>.imp_right (And.imp_right Prod.mk.inj)
  simp only [pattern,seven,pull,List.foldr_cons,List.foldr_nil,r,s,t,u,down] at *
  simp only [basis,valid,Right.base3,Twelve.diag,dualTag,dot3,point,Joint.image,Twelve.pack,
    stripe,nib,even,V] at *
  bv_decide
end MC.Cut.Strip.Supply
