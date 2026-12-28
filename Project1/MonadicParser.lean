import Project1.Uni
open Thai
namespace Monadic

-- a parser takes the input and returns an error, or a value and the rest of the input
def Parser (α : Type) := List Char → Except String (α × List Char)

-- succeed with a, consuming nothing
def pure (a : α) : Parser α := fun inp => .ok (a, inp)

-- andThen without the merging: f receives the value p returned
def bind (p : Parser α) (f : α → Parser β) : Parser β := fun inp =>
  match p inp with
  | .error e      => .error e
  | .ok (a, rest) => f a rest

-- this is what switches on `do`
instance : Monad Parser := { pure := pure, bind := bind }

def satisfy (pred : Char → Bool) : Parser Char
  | []        => .error "empty input"
  | c :: rest => if pred c then .ok (c, rest) else .error s!"unexpected {c}"

def orElse (p q : Parser α) : Parser α := fun inp =>
  match p inp with
  | .ok r    => .ok r
  | .error _ => q inp

def fail ( msg : String)  : Parser α := ( fun _ =>  .error msg)

def choice ( failMsg: String) ( ps : List (Parser α) ) : Parser α :=
  ps.foldr orElse ( fail failMsg )

-- lets us write p <|> q for orElse p q
instance : OrElse (Parser α) := ⟨fun p q => orElse p (q ())⟩

def opt (p : Parser α) : Parser (Option α) := fun inp =>
  match p inp with
  | .ok (a, rest) => .ok (some a, rest)
  | .error _      => .ok (none, inp)

def hasTyp (typs : List Char) (c : Char) : Bool :=
  match byGlyph? c with
  | some row => typs.contains row.typ
  | none     => false

def pIC := satisfy (hasTyp ['c', 'z'])
def pT  := satisfy (hasTyp ['t'])

def pV (id : String) : Parser Char :=
  match byId? id with
  | some row => satisfy (· == row.glyph)
  | none     => dbg_trace s!"Invalid Thai character id: {id}"
                fun _ => .error s!"Invalid Thai character id: {id}"

-- normalized: the same fields whatever order the letters were written in
structure Syllable where
  ic   : List Char
  v    : List Char
  tone : Option Char
  deriving Repr

-- p must account for every vowel and tone mark: if another one follows, p was
-- not the whole head, so fail. Looks at the next character without consuming it.
def syllHead (p : Parser α) : Parser α := fun inp =>
  match p inp with
  | .error e          => .error e
  | .ok (a, [])       => .ok (a, [])
  | .ok (a, c :: rest) =>
    if hasTyp ['v', 't'] c then .error s!"head goes on: {c}" else .ok (a, c :: rest)

-- a syllable head as data: its parts, in the order they are written
inductive Part where
  | IC                  -- initial consonant
  | T                   -- optional tone mark
  | V (id : String)     -- one vowel character, by its UNI id

-- read one part and add it to the syllable so far
def step (s : Syllable) : Part → Parser Syllable
  | .IC   => do let c ← pIC;    return { s with ic := s.ic ++ [c] }
  | .T    => do let t ← opt pT; return { s with tone := t }
  | .V id => do let c ← pV id;  return { s with v := s.v ++ [c] }

-- turn a list of parts into a parser: a fold in which every step is a parser
def build (parts : List Part) : Parser Syllable :=
  syllHead (parts.foldlM step { ic := [], v := [], tone := none })

-- one pattern per line, in the same order as ts.q
section
open Part

-- the initial consonant is written first
def IC_V : List (List Part) := [
  [IC, T, V "SARA_A"],                             -- กะ
  [IC, T, V "SARA_AA"],                            -- กา ก่า
  [IC, V "SARA_I", T],                             -- กิน กิ่ง
  [IC, V "SARA_U", T]                              -- กุ
]

-- part of the vowel is written before the initial consonant
def V_IC : List (List Part) := [
  [V "SARA_E", IC, T, V "SARA_AA", V "SARA_A"],    -- เกาะ
  [V "SARA_E", IC, V "SARA_I", T],                 -- เกิน
  [V "SARA_E", IC, T, V "SARA_AA"],                -- เก่า
  [V "SARA_E", IC, T, V "SARA_A"],                 -- เกะ
  [V "SARA_E", IC, T]                              -- เกง
]
end

def headPatterns : List (Parser Syllable) := (IC_V ++ V_IC).map build

def head := choice "invalid head pattern" headPatterns
#eval head  "กิ่ง".toList
#eval head  "ก่า".toList
#eval head  "เก่า".toList
#eval head  "เกาะ".toList
#eval head  "ก่าา".toList

-- to do (Jeff): choice : List (Parser α) → Parser α, then
-- def head : Parser Syllable := choice heads

-- until then: what each of the nine patterns says; exactly one should be ok
--#eval heads.map (· "กิ่ง".toList)
--#eval heads.map (· "ก่า".toList)
--#eval heads.map (· "เก่า".toList)
--#eval heads.map (· "เกาะ".toList)
--#eval heads.map (· "ก่าา".toList)      -- none: no such head
end Monadic
