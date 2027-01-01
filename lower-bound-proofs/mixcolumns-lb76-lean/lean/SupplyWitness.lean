import SupplyGlobal
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000

def sources : Word := [0x8,0x800,0x80000,0x8000000,0x80000080,0x8080,0x80800000,
    0x404,0x4000004,0x4040000]
def extra : List Gate := [(0x80080088,0x80800000),(0x80000,0x88800000)]
def local16 : List Gate := extra ++ ([(0x80000,0x8),(0x8,0x800),(0x4040000,0x808),
   (0x80008,0x8000000),(0x80008,0x80000080),(0x8080,0x808),(0x4000004,0x80080088),
   (0x80800000,0x8000000),(0x404,0x8888),(0x4040808,0x88800000),(0x8080008,0x8c8c),
   (0x8408008c,0x800),(0x8408008c,0x8c840808),(0x8c8c,0x88c0884)] : List Gate).reverse

theorem basisTest : basis 0x8888 0x880088 0x88880000 := by
  unfold basis valid
  native_decide

theorem exact16 :
    (∀ I G, containsAll I G → ready I G → basic I → small I 7 → 16 ≤ G.length) ∧
    containsAll sources local16 ∧ ready sources local16 ∧ basic sources ∧ small sources 7 ∧
    local16.length = 16 := by
  have l : sources.all singleLane ∧
      [3,11,19,27].all (fun i => sources.all fun x => !(x.getLsbD i) || (x == unit i)) ∧
      (primary (col 3)).all (local16.map val ++ sources).contains ∧
      ([0x8888,0x880088,0x88880000]:Word).all (local16.map val ++ sources).contains := by native_decide
  have on (x) (m : x ∈ ([0x8888,0x880088,0x88880000]:Word)) :=
    List.contains_iff_mem.mp (List.all_eq_true.mp l.2.2.2 x m)
  refine ⟨fun _ _ => oneSide,legalOK (by native_decide),
    ⟨fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp l.2.2.1 _ m),
     _,on 0x8888 (by decide),_,on 0x880088 (by decide),_,on 0x88880000 (by decide),basisTest⟩,
     ⟨fun _ m => singleOK (List.all_eq_true.mp l.1 _ m),?_⟩,
     by unfold small;native_decide,by decide⟩
  intro i m x h e
  have y := List.all_eq_true.mp (List.all_eq_true.mp l.2.1 i m) x h
  simpa only [e,Bool.not_true,Bool.false_or,beq_iff_eq] using y
#print axioms exact16
end MC.Cut.Strip.Supply

namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 7500000
set_option maxRecDepth 17000
variable {G F : List Gate} {x y : Mask} {i : Nat}
noncomputable section
open Classical
def Trace (x : Mask) : List Gate → Bool
  | [] => (primary (col 4)).contains x
  | g::gs => witness.contains g && (x == g.1 || x == g.2) && Trace (val g) gs

theorem traced {Q : List Gate} (h : Trace x Q) : path witness 4 x := by
  induction Q generalizing x with
  | nil => exact ⟨x,List.contains_iff_mem.mp h,.here⟩
  | cons g Q ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨m,e⟩ := Bool.and_eq_true_iff.mp a
    simp only [Bool.or_eq_true,beq_iff_eq] at e
    exact pathParent (List.contains_iff_mem.mp m) e (ih b)

theorem validWitness : Valid witness := ⟨correct88,Zones.freshWires (by native_decide)⟩

theorem available {Q : List Gate} (h : Trace x Q) (b : x ∈ box (stage witness) 4 witness) :
    x ∈ available3 witness := by
  have y : usedAt witness 4 x := decide_eq_true (.inl (traced h))
  refine from3 validWitness (List.Subset.refl _) ?_ (.inl (borrowed (i:=3) (.inr rfl) b y))
  rcases (boxInfo (stage witness) 4 witness).2.2 _ b with s|⟨g,m,rfl,_⟩
  · exact (stageInfo validWitness.fr).2.1 s
  exact tailVal (List.mem_map_of_mem m)

theorem witnessTwo : Supply.finish (available3 witness) 2 := by
  have first : (0x8888:Mask) ∈ available3 witness :=
    available (Q:=[(0x8888,0x10),(0x8898,0x10101010)]) (by native_decide) (by native_decide)
  have second : (0x80080088:Mask) ∈ available3 witness :=
    available (Q:=[(0x80080088,0x90900000),(0x10980088,0x8898)]) (by native_decide) (by native_decide)
  have third : (0x88800000:Mask) ∈ available3 witness :=
    available (Q:=[(0x10001010,0x88800000),(0x98801010,0x80000)]) (by native_decide) (by native_decide)
  have a (x) (h : x ∈ store3 witness) : x ∈ available3 witness :=
    List.mem_append.mpr (.inr h)
  refine ⟨Supply.extra,by decide,?_,?_⟩
  · exact ⟨List.mem_cons_of_mem _ second,List.mem_cons_of_mem _ (a 0x80800000 (by native_decide)),
      a 0x80000 (by native_decide),third,True.intro⟩
  exact ⟨0x8888,List.mem_append.mpr (.inr first),0x880088,List.mem_cons_self,
    0x88880000,List.mem_cons_of_mem _ List.mem_cons_self,Supply.basisTest⟩

theorem applies : Funded witness := by
  by_cases l : 2 ≤ delta witness 4
  · obtain ⟨H,k,w,u⟩ := witnessTwo
    exact ⟨H,Nat.le_trans k l,w,u⟩
  have n : near witness 4 := by unfold near W;native_decide
  exact automatic validWitness (by by_cases z : delta witness 4 = 0;exact .inl z;exact .inr ⟨by omega,n⟩)

def Class88 (F : List Gate) := Valid F ∧ Funded F ∧ repeats F ≤ absent F

theorem countWitness : routedCost witness = 88 ∧ repeats witness = 0 ∧ absent witness = 0 := by
  have u : Forward witness (witness.map Example.tag) :=
    ⟨asRun correct88,validWitness.fr,(Example.totals.1 ▸ Example.record)⟩
  have y := dirtyCount witness Example.tag
  have v := cap u
  have d := Example.totals.2.2.2.2.1
  rw [show (dirty witness Example.tag).length = 0 by omega,Nat.mul_zero] at v
  have k := balance witness
  have f := upperExposure validWitness
  have b := funded88 validWitness applies
  have g := size88
  omega

theorem exact88 :
    (∀ F, Class88 F → 88 ≤ F.length) ∧ (Class88 witness ∧ witness.length = 88) := by
  have m := countWitness
  exact ⟨fun _ p => paid88 p.1 p.2.1 p.2.2,⟨validWitness,applies,by omega⟩,size88⟩
#print axioms exact88
end
end MC.Cut.Strip.Routes
