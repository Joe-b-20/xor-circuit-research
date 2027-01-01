import Distribution
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 9000

/-- Canonicalize a boundary sum. Its evaluation is unchanged under every bit assignment. -/
def reduceWord (w : Word) := w.foldr insertBit []
theorem reduceEval (f : Mask → Bool) (w : Word) :
    parity f (reduceWord w) = parity f w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change parity f (insertBit a (reduceWord w)) = (f a ^^ parity f w)
    rw [insertEval,ih]

def lanes (t : Bool) := if t then [0,1,2,3,4,5] else [0,6,7]
def markerWords (t : Bool) := (lanes t).map fun j =>
  reduceWord ((List.range 4).flatMap fun i => [unit (8*i+j),(rows t)[8*i+j]!])

abbrev Bundle := List Word
abbrev Menus := Std.HashMap Mask (List Bundle)

def menus (t : Bool) :=
  let L := (candidates t).flatMap fun p =>
    (core t).map fun b => (p.1 ^^^ b,p.2.map (insertBit b))
  L.foldl (fun (M : Menus) p =>
    M.insert p.1 (p.2::M[p.1]?.getD [])) ∅

theorem menuEntry {t : Bool} {h b : Mask} {L : Bundle}
    (c : (h,L) ∈ candidates t) (m : b ∈ core t) :
    (L.map (insertBit b)) ∈ ((menus t)[h ^^^ b]?).getD [] := by
  let supply := (candidates t).flatMap fun p =>
    (core t).map fun b => (p.1 ^^^ b,p.2.map (insertBit b))
  have a : (h ^^^ b,L.map (insertBit b)) ∈ supply :=
    List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr ⟨b,m,rfl⟩⟩
  let step (M : Menus) (p : Mask × Bundle) := M.insert p.1 (p.2::M[p.1]?.getD [])
  have f (S : List (Mask × Bundle)) (M : Menus)
      (q : (h ^^^ b,L.map (insertBit b)) ∈ S ∨ L.map (insertBit b) ∈ (M[h ^^^ b]?).getD []) :
      L.map (insertBit b) ∈ ((S.foldl step M)[h ^^^ b]?).getD [] := by
    induction S generalizing M with
    | nil => simpa using q
    | cons p S ih =>
      apply ih
      rw [List.mem_cons] at q
      rcases q with (e|i)|j
      · subst p;right;simp [step]
      · exact .inl i
      right
      by_cases e : p.1 = h ^^^ b
      · simp [step,e,j]
      · simpa [step,Std.HashMap.getElem?_insert,e,Ne.symm e] using j
  exact f supply ∅ (.inl a)

def choices (S : List Bundle) (k : Nat) : List Bundle :=
  S.flatMap fun L => L.flatMap fun a =>
    (L.filter fun b => a != b).flatMap fun b =>
    if k = 2 then [[a,b]] else
      (L.filter fun c => a != c && b != c).map fun c => [a,b,c]

theorem choice_mem {S : List Bundle} {L X : Bundle} (i : L ∈ S) (sub : X ⊆ L)
    (d : X.Nodup) (size : X.length = 2 ∨ X.length = 3) : X ∈ choices S X.length := by
  refine List.mem_flatMap.mpr ⟨_,i,?_⟩
  match X with
  | [] | [_] => simp at size
  | a::b::l =>
    obtain ⟨u,v,w⟩ := List.cons_subset.mp sub |>.imp_right List.cons_subset.mp
    obtain ⟨ab,al,bl,_⟩ := (show a ≠ b ∧ a ∉ l ∧ b ∉ l ∧ l.Nodup by
      simp only [List.nodup_cons,List.mem_cons,not_or] at d;exact ⟨d.1.1,d.1.2,d.2⟩)
    refine List.mem_flatMap.mpr ⟨a,u,List.mem_flatMap.mpr ⟨b,List.mem_filter.mpr ⟨v,by simp [ab]⟩,?_⟩⟩
    match l with
    | [] => simp
    | [c] =>
      simp only [List.mem_singleton] at al bl
      simp [al,bl,w (by simp : c ∈ [c])]
    | _::_::_ => simp at size

def route (W : List Word) (a b c d : Word) :=
  W.contains (reduceWord (a ++ b ++ c ++ d))
def routeA (W : List Word) : Bundle → Bundle → Bool
  | [a,b,c],[d,e] => route W a b c d || route W a b c e
  | _,_ => false
def routeB (W : List Word) (A B C : Bundle) :=
  A.any fun a => B.any fun b =>
    W.contains (reduceWord (a ++ b ++ C.flatten))

def goodMenu (W : List Word) (S : List Bundle) :=
  let P := choices S 2
  let T := choices S 3
  (T.all fun A => P.all fun B => !(decide (A ++ B).Nodup) || routeA W A B) &&
  (P.all fun A => P.all fun B => !(decide (A ++ B).Nodup) ||
    P.all fun C => !(decide (A ++ B ++ C).Nodup) ||
      (reduceWord ((A ++ B ++ C).flatten)).isEmpty ||
      routeB W A B C || routeB W A C B || routeB W B C A)

def testMenus (t : Bool) :=
  let W := markerWords t
  (menus t).toList.all fun p => goodMenu W p.2

theorem passed (t : Bool) : testMenus t = true := by cases t <;> native_decide

theorem menuGood (t : Bool) (l : Mask) :
    goodMenu (markerWords t) (((menus t)[l]?).getD []) = true := by
  cases z : (menus t)[l]? with
  | none => rfl
  | some S =>
      exact List.all_eq_true.mp (passed t) (l,S)
        (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr z)

#print axioms MC.Reverse.menuGood
end MC.Reverse
