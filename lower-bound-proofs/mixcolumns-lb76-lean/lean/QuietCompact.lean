import QuietGifts
namespace MC.QuietGifts
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 80000000
set_option maxRecDepth 65536
abbrev Wire := Val × BitVec 4

def simple (h : Bool) (x : Val) :=
  if h then x < 16 ∨ x &&& 240 = 16 ∨ x &&& 240 = 32 ∨ x &&& 240 = 64 ∨ x &&& 240 = 128 ∨
    x = 48 ∨ x = 80 ∨ x = 96 ∨ x = 144 ∨ x = 160 ∨ x = 192
  else x &&& 15 = 0 ∨ x &&& 15 = 1 ∨ x &&& 15 = 2 ∨ x &&& 15 = 4 ∨ x &&& 15 = 8 ∨
    x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 9 ∨ x = 10 ∨ x = 12

def light (x : Val) :=
  (x &&& 15 = 0 ∨ x &&& 15 = 7 ∨ x &&& 15 = 11 ∨ x &&& 15 = 13 ∨ x &&& 15 = 14) ∧
  ((x ^^^ (x >>> 1) ^^^ (x >>> 2) ^^^ (x >>> 3)) &&& 16) = 0

def can (h : Bool) (A : List Wire) (p : Wire) :=
  simple h p.1 ∨ ∃ r ∈ A, r.2 < p.2 ∧
    (ready h (p.1 ^^^ r.1) ∨ ∃ s ∈ A, s.2 < p.2 ∧ p.1 = r.1 ^^^ s.1)

def run (h strong : Bool) (d : Val) (R A : List Wire) : Prop :=
  (∀ p ∈ R, (strong = false ∧ p.1 = d) ∨ can h (R ++ A) p) ∧
  (∀ p ∈ A, (p.1 = d ∧ (h = false ∨ strong = false ∨ light d)) ∨ can h (R ++ A) p)

def outs (i j k l : BitVec 4) : List Wire := [(227,i),(214,j),(188,k),(121,l)]

private def seek (f : Wire → Prop) : List Wire → Prop
  | [] => False
  | a::r => f a ∨ seek f r

private theorem witness {a : Wire} {L : List Wire} {f : Wire → Prop} (k : a ∈ L) (v : f a) : seek f L := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    rw [seek]
    rcases List.mem_cons.mp k with rfl|m
    · exact .inl v
    exact .inr (ih m)

private def test (h : Bool) (A : List Wire) (p : Wire) :=
  simple h p.1 ∨ seek (fun r => r.2 < p.2 ∧
    (ready h (p.1 ^^^ r.1) ∨ seek (fun s => s.2 < p.2 ∧ p.1 = r.1 ^^^ s.1) A)) A

private theorem compile {h : Bool} {A : List Wire} {p : Wire} (y : can h A p) : test h A p := by
  rcases y with a|⟨r,m,k,b⟩
  · exact .inl a
  right
  apply witness m
  refine ⟨k,b.imp_right ?_⟩
  rintro ⟨s,n,l,e⟩
  exact witness n ⟨l,e⟩
private theorem bad00 (d e f : Val) (i j k l te tf : BitVec 4) :
    ¬run false false d (outs i j k l) [(e,te), (f,tf)] := by
  intro u
  have h0 := (u.1 ((227 : Val),i) (by simp [outs])).imp_right compile
  have h1 := (u.1 ((214 : Val),j) (by simp [outs])).imp_right compile
  have h2 := (u.1 ((188 : Val),k) (by simp [outs])).imp_right compile
  have h3 := (u.1 ((121 : Val),l) (by simp [outs])).imp_right compile
  have h4 := (u.2 (e,te) (by simp [outs])).imp_right compile
  have h5 := (u.2 (f,tf) (by simp [outs])).imp_right compile
  clear u
  simp only [test,outs,List.cons_append,List.nil_append,seek] at *
  unfold ready simple at *;unfold light at *
  bv_decide (config := {timeout := 120})

private theorem bad01 (d e f g : Val) (i j k l te tf tg : BitVec 4) :
    ¬run false true d (outs i j k l) [(e,te), (f,tf), (g,tg)] := by
  intro u
  have h0 := (u.1 ((227 : Val),i) (by simp [outs])).imp_right compile
  have h1 := (u.1 ((214 : Val),j) (by simp [outs])).imp_right compile
  have h2 := (u.1 ((188 : Val),k) (by simp [outs])).imp_right compile
  have h3 := (u.1 ((121 : Val),l) (by simp [outs])).imp_right compile
  have h4 := (u.2 (e,te) (by simp [outs])).imp_right compile
  have h5 := (u.2 (f,tf) (by simp [outs])).imp_right compile
  have h6 := (u.2 (g,tg) (by simp [outs])).imp_right compile
  clear u
  simp only [test,outs,List.cons_append,List.nil_append,seek] at *
  unfold ready simple at *;unfold light at *
  bv_decide (config := {timeout := 120})

private theorem bad10 (d e f g : Val) (i j k l te tf tg : BitVec 4) :
    ¬run true false d (outs i j k l) [(e,te), (f,tf), (g,tg)] := by
  intro u
  have h0 := (u.1 ((227 : Val),i) (by simp [outs])).imp_right compile
  have h1 := (u.1 ((214 : Val),j) (by simp [outs])).imp_right compile
  have h2 := (u.1 ((188 : Val),k) (by simp [outs])).imp_right compile
  have h3 := (u.1 ((121 : Val),l) (by simp [outs])).imp_right compile
  have h4 := (u.2 (e,te) (by simp [outs])).imp_right compile
  have h5 := (u.2 (f,tf) (by simp [outs])).imp_right compile
  have h6 := (u.2 (g,tg) (by simp [outs])).imp_right compile
  clear u
  simp only [test,outs,List.cons_append,List.nil_append,seek] at *
  unfold ready simple at *;unfold light at *
  bv_decide (config := {timeout := 120})

private theorem bad11 (d e f g h : Val) (i j k l te tf tg th : BitVec 4) :
    ¬run true true d (outs i j k l) [(e,te), (f,tf), (g,tg), (h,th)] := by
  intro u
  have h0 := (u.1 ((227 : Val),i) (by simp [outs])).imp_right compile
  have h1 := (u.1 ((214 : Val),j) (by simp [outs])).imp_right compile
  have h2 := (u.1 ((188 : Val),k) (by simp [outs])).imp_right compile
  have h3 := (u.1 ((121 : Val),l) (by simp [outs])).imp_right compile
  have h4 := (u.2 (e,te) (by simp [outs])).imp_right compile
  have h5 := (u.2 (f,tf) (by simp [outs])).imp_right compile
  have h6 := (u.2 (g,tg) (by simp [outs])).imp_right compile
  have h7 := (u.2 (h,th) (by simp [outs])).imp_right compile
  clear u
  simp only [test,outs,List.cons_append,List.nil_append,seek] at *
  unfold ready simple at *;unfold light at *
  bv_decide (config := {timeout := 120})

variable {h strong : Bool} {d : Val} {R A : List Wire} {p : Wire}

private theorem more (u : can h (R ++ A) p) : can h (R ++ (0,0)::A) p := by
  have inc : R ++ A ⊆ R ++ (0,0)::A := by
    intro x m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem _))
  rcases u with u|⟨r,m,l,y⟩
  · exact .inl u
  refine .inr ⟨r,inc m,l,y.imp_right ?_⟩
  rintro ⟨s,q,k,t⟩
  exact ⟨s,inc q,k,t⟩

private theorem extend (u : run h strong d R A) : run h strong d R ((0,0)::A) := by
  refine ⟨fun x m => (u.1 x m).imp_right more,?_⟩
  intro p m
  rcases List.mem_cons.mp m with rfl|m
  · right;left;unfold simple;cases h <;> decide
  exact (u.2 _ m).imp_right more

def floor (h strong : Bool) := if h then (if strong then 5 else 4) else (if strong then 4 else 3)

theorem runLength (u : run h strong d R A) (v : R.map Prod.fst = targets) :
    floor h strong ≤ A.length := by
  apply Nat.le_of_not_gt;intro w
  suffices ∃ B, run h strong d R B ∧ B.length + 1 = floor h strong by
    obtain ⟨B,y,z⟩ := this
    cases R with
    | nil => simp [targets] at v
    | cons a R =>
      cases R with
      | nil => simp [targets] at v
      | cons b R =>
        cases R with
        | nil => simp [targets] at v
        | cons c R =>
          cases R with
          | nil => simp [targets] at v
          | cons e R =>
            simp [targets] at v
            obtain ⟨va,vb,vc,ve,rfl⟩ := v
            have eq : [a,b,c,e] = outs a.2 b.2 c.2 e.2 := by
              unfold outs;cases a;cases b;cases c;cases e;simp_all
            rw [eq] at y
            cases h <;> cases strong <;> simp [floor] at z
            all_goals
              match B with
              | [g,h] => first | exact bad00 _ _ _ _ _ _ _ _ _ y | simp at z
              | [g,h,i] => first | exact bad01 _ _ _ _ _ _ _ _ _ _ _ y | exact bad10 _ _ _ _ _ _ _ _ _ _ _ y | simp at z
              | [g,h,i,j] => first | exact bad11 _ _ _ _ _ _ _ _ _ _ _ _ _ y | simp at z
              | [] => simp at z
              | [_] => simp at z
              | _::_::_::_::_::_ => simp at z
  have pad (n : Nat) : ∃ B, run h strong d R B ∧ B.length = A.length + n := by
    induction n with
    | zero => exact ⟨A,u,rfl⟩
    | succ n ih =>
      obtain ⟨B,q,e⟩ := ih
      exact ⟨(0,0)::B,extend q,by rw [List.length_cons,e,Nat.add_assoc]⟩
  obtain ⟨B,q,e⟩ := pad (floor h strong - A.length - 1)
  exact ⟨B,q,by omega⟩
end MC.QuietGifts
