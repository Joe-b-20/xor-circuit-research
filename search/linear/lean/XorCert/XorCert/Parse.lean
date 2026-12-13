import XorCert.Spec

/-!
# Parsers for the raw source files, evaluated by the kernel

A certificate embeds each source file (the NIST-format circuit `*.circ.txt` / `*.ncff` and the
matrix `*.mat.txt`) byte for byte, as a list of small hexadecimal natural-number literals, each
holding 7 consecutive bytes of the file (see `fileBytes`).  The functions here turn those bytes
into a `Circuit` and a `Matrix`; the certificate proves, by kernel evaluation, that they give
exactly the circuit and matrix literals its main theorem is about.  So the Python generator is
not trusted to translate the files: these parsers define what a file means, and they are part of
the trusted base (read them!).

Strings are not used: a `String` literal is UTF-8 bytes, and decoding one in the kernel takes
seconds per few hundred characters.  Bytes are extracted from the literals with `Nat.div`/`Nat.mod`
(accelerated in the kernel) and handled as `List Nat`.

**Lexing** (both formats): lines end at `\n`; `%` or `#` starts a comment that runs to the end of
the line; tokens are separated by space, tab or `\r`; empty lines are dropped.

**Circuit file** (NIST circuit file format, XOR/XNOR straight-line program):
* before `begin SLP`: a line whose first token is `Inputs:` gives the input names in order, one
  whose first token is `Outputs:` the output names in order (each at most once); a name is a
  token, and a token `p<a>:p<b>` (same letters `p`, decimal `a ≤ b`) stands for `p<a> .. p<b>`.
  Every other line is ignored (`begin circuit`, `Internal:`, `GateSyntax:` ...).
* `begin SLP` starts the program; every line up to `end SLP` must be `XOR z a b` or
  `XNOR z a b`: `a` and `b` must already be defined (an input or an earlier gate), `z` must be new.
  Gate `k` of the program is gate `k` of the circuit.
* after `end SLP` only `end circuit` may follow.
* inputs must be distinct; each output name must be defined (it may be an input).
  Output `r` of the circuit is the signal named by the `r`-th output name.

**Matrix file** (NIST matrix format): the tokens are decimal numbers: `1`, the number of rows
`R`, the number of columns `C`, then `R*C` bits row by row (bit `j` of a row is the coefficient of
input `j`), optionally followed by `R` output constants (bits).
-/

namespace XorCert.Parse

/-! ## Bytes

A file is given as a list of chunks: the file's bytes cut into pieces of at most 7 bytes, in
order.  A chunk is the number whose hexadecimal digits are `01` followed by its bytes: `0x01414243`
is the 3 bytes `ABC`.  The leading `01` fixes the length of the chunk exactly.  (Chunks are kept
below 2^57: the kernel handles such numbers fast, while extracting bytes from long literals of
repetitive text, such as a matrix file's `0 1 0 1 ...`, is dramatically slow.)
-/

/-- Bytes `k-1, ..., 0` of `v` counted from the top of a `len`-byte number (byte `i` from the
top is `(v >>> (8 * (len - 1 - i))) % 256`), prepended to `acc`. -/
def takeBytes (v len : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => takeBytes v len k ((v >>> (8 * (len - 1 - k))) % 256 :: acc)

/-- The bytes of one chunk `v` (the leading `01` removed); `none` unless `v` is `01` followed by
at most 7 bytes. -/
def chunkBytes (v : Nat) : Option (List Nat) :=
  let len := Nat.log2 v / 8
  bif Nat.beq (v >>> (8 * len)) 1 && Nat.ble len 7 then some (takeBytes v len len []) else none

/-- The bytes of a file given as its chunks. -/
def fileBytes : List Nat → Option (List Nat)
  | [] => some []
  | v :: vs =>
    match chunkBytes v, fileBytes vs with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-! ## Lexer -/

/-- Push a token (kept reversed while it is read) onto a line (kept reversed). -/
def pushTok (tok : List Nat) (line : List (List Nat)) : List (List Nat) :=
  match tok with
  | [] => line
  | _ => tok.reverse :: line

/-- Push a line onto the list of lines (kept reversed); empty lines are dropped. -/
def pushLine (line : List (List Nat)) (ls : List (List (List Nat))) : List (List (List Nat)) :=
  match line with
  | [] => ls
  | _ => line.reverse :: ls

/-- Lexer state machine: `com` is true inside a comment.  The first test sends the common case
(a byte above `%`, i.e. a letter, digit, `:` ...) straight to the token or the comment. -/
def lexAux : List Nat → Bool → List Nat → List (List Nat) → List (List (List Nat)) →
    List (List (List Nat))
  | [], _, tok, line, ls => (pushLine (pushTok tok line) ls).reverse
  | b :: bs, com, tok, line, ls =>
    bif Nat.blt 37 b then
      (bif com then lexAux bs true [] line ls else lexAux bs false (b :: tok) line ls)
    else bif Nat.beq b 10 then lexAux bs false [] [] (pushLine (pushTok tok line) ls)
    else bif com then lexAux bs true [] line ls
    else bif Nat.beq b 37 || Nat.beq b 35 then lexAux bs true [] (pushTok tok line) ls
    else bif Nat.beq b 32 || Nat.beq b 9 || Nat.beq b 13 then lexAux bs false [] (pushTok tok line) ls
    else lexAux bs false (b :: tok) line ls

/-- Lines of tokens; a token is its list of bytes. -/
def lex (bs : List Nat) : List (List (List Nat)) := lexAux bs false [] [] []

/-! ## Tokens -/

/-- Equality of byte lists. -/
def eqB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.beq a b && eqB as bs
  | _, _ => false

/-- A byte list as a number: a leading 1, then its bytes in base 256 (injective). -/
def rawKey (t : List Nat) : Nat := t.foldl (fun k b => k * 256 + b) 1

def isDigit (b : Nat) : Bool := Nat.blt 47 b && Nat.blt b 58
def isLetter (b : Nat) : Bool := (Nat.blt 64 b && Nat.blt b 91) || (Nat.blt 96 b && Nat.blt b 123)

/-- A decimal number: nonempty, digits only, no leading zero (except `0` itself). -/
def decimal (t : List Nat) : Option Nat :=
  match t with
  | [] => none
  | [48] => some 0
  | 48 :: _ => none
  | _ => bif t.all isDigit then some (t.foldl (fun k b => k * 10 + (b - 48)) 0) else none

/-- A name as a number, injective on byte lists: a name made of one letter `c` and a decimal
number `d` (`x12`, `t3`) gets the short even key `2 * (128 * d + c)`; any other token the odd
key `2 * rawKey t + 1`.  (Short keys keep the name table shallow.) -/
def keyOf (t : List Nat) : Nat :=
  match t with
  | c :: ds =>
    bif isLetter c then
      match decimal ds with
      | some d => 2 * (128 * d + c)
      | none => 2 * rawKey t + 1
    else 2 * rawKey t + 1
  | [] => 1

/-- Decimal digits of `v` (most significant first), appended to `acc`; `fuel` bounds the number
of digits. -/
def digitsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | f + 1, v, acc =>
    bif Nat.blt v 10 then (v + 48) :: acc else digitsAux f (v / 10) ((v % 10 + 48) :: acc)

/-- Decimal digits of `v` (`v < 10^40`). -/
def digits (v : Nat) : List Nat := digitsAux 40 v []

/-- `"p<a>"` split into letters `p` (nonempty) and decimal `a`. -/
def splitName (t : List Nat) : Option (List Nat × Nat) :=
  let p := t.takeWhile isLetter
  match p with
  | [] => none
  | _ => (decimal (t.drop p.length)).map fun a => (p, a)

/-- Split a token at its first `:`. -/
def splitColon : List Nat → List Nat → Option (List Nat × List Nat)
  | [], _ => none
  | b :: bs, acc => bif Nat.beq b 58 then some (acc.reverse, bs) else splitColon bs (b :: acc)

/-- Keys of `p<a> .. p<a + count - 1>`. -/
def rangeKeys (p : List Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | c + 1, a => keyOf (p ++ digits a) :: rangeKeys p c (a + 1)

/-- The name keys a token stands for: itself, or the names of a range `p<a>:p<b>`. -/
def expandTok (t : List Nat) : Option (List Nat) :=
  match splitColon t [] with
  | none => some [keyOf t]
  | some (l, r) =>
    match splitName l, splitName r with
    | some (p, a), some (q, b) =>
      bif eqB p q && Nat.ble a b then some (rangeKeys p (b + 1 - a) a) else none
    | _, _ => none

/-- Expand a list of tokens. -/
def expandToks : List (List Nat) → Option (List Nat)
  | [] => some []
  | t :: ts =>
    match expandTok t, expandToks ts with
    | some a, some b => some (a ++ b)
    | _, _ => none

/-! ## Circuit files -/

def isNone : Option Nat → Bool
  | none => true
  | some _ => false

/-- A binary trie from name keys to signal indices: the path to key `k` is the bits of `k`,
least significant first, until what is left of `k` is 0. -/
inductive Trie where
  | leaf
  | node (v : Option Nat) (l r : Trie)

/-- The value stored under key `k`. -/
def Trie.find : Trie → Nat → Option Nat
  | .leaf, _ => none
  | .node v l r, k =>
    bif Nat.beq k 0 then v else bif Nat.beq (k % 2) 0 then l.find (k / 2) else r.find (k / 2)

/-- Store `i` under the new key `k`; `none` if `k` is already present or longer than `fuel`
bits. -/
def Trie.insert : Nat → Trie → Nat → Nat → Option Trie
  | 0, _, _, _ => none
  | f + 1, t, k, i =>
    let (v, l, r) := match t with
      | .leaf => ((none : Option Nat), Trie.leaf, Trie.leaf)
      | .node v l r => (v, l, r)
    bif Nat.beq k 0 then (bif isNone v then some (.node (some i) l r) else none)
    else bif Nat.beq (k % 2) 0 then (Trie.insert f l (k / 2) i).map fun l' => .node v l' r
    else (Trie.insert f r (k / 2) i).map fun r' => .node v l r'

/-- Names of up to 64 bytes. -/
def keyFuel : Nat := 520

/-- Signal index of a name key. -/
def lookup (k : Nat) (t : Trie) : Option Nat := t.find k

/-- Add the inputs to the table: signal `i` for the `i`-th name; `none` on a repeated name. -/
def addInputs : List Nat → Nat → Trie → Option Trie
  | [], _, t => some t
  | k :: ks, i, t =>
    match t.insert keyFuel k i with
    | some t' => addInputs ks (i + 1) t'
    | none => none

/-- Resolve the output names. -/
def resolve (t : Trie) : List Nat → Option (List (Option Nat))
  | [] => some []
  | k :: ks =>
    match lookup k t, resolve t ks with
    | some i, some os => some (some i :: os)
    | _, _ => none

/-- Parser state. -/
structure St where
  /-- 0 before `begin SLP`, 1 inside the program, 2 after `end SLP` -/
  phase : Nat
  inputs : Option (List Nat)
  outputs : Option (List Nat)
  /-- name key ↦ signal -/
  table : Trie
  /-- number of signals defined -/
  count : Nat
  /-- number of inputs -/
  inputCount : Nat
  /-- gates, newest first -/
  gates : List (Nat × Nat)
  /-- indices of the XNOR gates, newest first -/
  xnor : List Nat

def tokInputs : List Nat := [73, 110, 112, 117, 116, 115, 58]      -- "Inputs:"
def tokOutputs : List Nat := [79, 117, 116, 112, 117, 116, 115, 58] -- "Outputs:"
def tokBegin : List Nat := [98, 101, 103, 105, 110]                 -- "begin"
def tokEnd : List Nat := [101, 110, 100]                            -- "end"
def tokSLP : List Nat := [83, 76, 80]                               -- "SLP"
def tokCircuit : List Nat := [99, 105, 114, 99, 117, 105, 116]      -- "circuit"
def tokXOR : List Nat := [88, 79, 82]                               -- "XOR"
def tokXNOR : List Nat := [88, 78, 79, 82]                          -- "XNOR"

/-- A gate line `z := a op b`. -/
def gateLine (s : St) (neg : Bool) (z a b : List Nat) : Option St :=
  match lookup (keyOf a) s.table, lookup (keyOf b) s.table with
  | some ia, some ib =>
    (s.table.insert keyFuel (keyOf z) s.count).map fun t =>
      { s with table := t, count := s.count + 1, gates := (ia, ib) :: s.gates,
               xnor := bif neg then ((s.count - s.inputCount) :: s.xnor) else s.xnor }
  | _, _ => none

/-- Is the line exactly the two tokens `x y`? -/
def isPair : List (List Nat) → List Nat → List Nat → Bool
  | [a, b], x, y => eqB a x && eqB b y
  | _, _, _ => false

/-- One line. -/
def stepLine (s : St) (line : List (List Nat)) : Option St :=
  match s.phase with
  | 0 =>
    bif isPair line tokBegin tokSLP then
      match s.inputs with
      | some ins =>
        match addInputs ins 0 .leaf with
        | some t => some { s with phase := 1, table := t, count := ins.length, inputCount := ins.length }
        | none => none
      | none => none
    else
      match line with
      | b :: rest =>
        bif eqB b tokInputs then
          match s.inputs, expandToks rest with
          | none, some ks => some { s with inputs := some ks }
          | _, _ => none
        else bif eqB b tokOutputs then
          match s.outputs, expandToks rest with
          | none, some ks => some { s with outputs := some ks }
          | _, _ => none
        else some s
      | [] => some s
  | 1 =>
    bif isPair line tokEnd tokSLP then some { s with phase := 2 }
    else
      match line with
      | [op, z, a, b] =>
        bif eqB op tokXOR then gateLine s false z a b
        else bif eqB op tokXNOR then gateLine s true z a b
        else none
      | _ => none
  | _ => bif isPair line tokEnd tokCircuit then some s else none

def stepLines : Option St → List (List (List Nat)) → Option St
  | s, [] => s
  | none, _ :: _ => none
  | some s, l :: ls => stepLines (stepLine s l) ls

/-- The circuit of a circuit file's bytes. -/
def parseCircuitBytes (bs : List Nat) : Option Circuit :=
  match stepLines (some ⟨0, none, none, .leaf, 0, 0, [], []⟩) (lex bs) with
  | some s =>
    match s.phase, s.inputs, s.outputs with
    | 2, some ins, some outs =>
      (resolve s.table outs).map fun os =>
        { n := ins.length, gates := s.gates.reverse, outputs := os, xnor := s.xnor.reverse }
    | _, _, _ => none
  | none => none

/-- The circuit of a circuit file given as its chunks. -/
def parseCircuit (lines : List Nat) : Option Circuit :=
  (fileBytes lines).bind parseCircuitBytes

/-! ## Matrix files -/

def numbers : List (List Nat) → Option (List Nat)
  | [] => some []
  | t :: ts =>
    match decimal t, numbers ts with
    | some a, some b => some (a :: b)
    | _, _ => none

/-- Read one row of `c` bits: (mask, rest); `p` is the weight `2^j` of the next bit. -/
def readRow : Nat → List Nat → Nat → Nat → Option (Nat × List Nat)
  | 0, bs, _, acc => some (acc, bs)
  | c + 1, b :: bs, p, acc =>
    bif Nat.beq b 0 then readRow c bs (p * 2) acc
    else bif Nat.beq b 1 then readRow c bs (p * 2) (acc + p)
    else none
  | _ + 1, [], _, _ => none

/-- Read `r` rows of `c` bits. -/
def readRows : Nat → Nat → List Nat → Option (List Nat × List Nat)
  | 0, _, bs => some ([], bs)
  | r + 1, c, bs =>
    match readRow c bs 1 0 with
    | some (row, rest) =>
      match readRows r c rest with
      | some (rows, rest') => some (row :: rows, rest')
      | none => none
    | none => none

/-- Output constants: bits. -/
def readConsts : List Nat → Option (List Bool)
  | [] => some []
  | b :: bs =>
    bif Nat.beq b 0 then (readConsts bs).map (false :: ·)
    else bif Nat.beq b 1 then (readConsts bs).map (true :: ·)
    else none

/-- The matrix of a matrix file's bytes. -/
def parseMatrixBytes (bs : List Nat) : Option Matrix :=
  match numbers (lex bs).flatten with
  | some (1 :: r :: c :: rest) =>
    match readRows r c rest with
    | some (rows, []) => some { n := c, rows := rows }
    | some (rows, cs) =>
      bif Nat.beq cs.length r then
        (readConsts cs).map fun consts =>
          bif consts.any id then { n := c, rows := rows, consts := consts }
          else { n := c, rows := rows }
      else none
    | none => none
  | _ => none

/-- The matrix of a matrix file given as its chunks. -/
def parseMatrix (lines : List Nat) : Option Matrix :=
  (fileBytes lines).bind parseMatrixBytes

end XorCert.Parse
