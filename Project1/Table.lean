
namespace QTable

/-! A first approximation of a q table, following q's own definitions:
    a dictionary is two lists of equal length, a table is a dictionary
    from column names to columns of equal length. -/

-- the universe of column types: q's type letters
inductive Ty where
  | int | float | bool | char | sym | str
  deriving Repr, DecidableEq

abbrev Ty.denote : Ty → Type
  | .int => Int | .float => Float | .bool => Bool | .char => Char | .sym => String | .str => String

-- a column: a type code and an array of that type (a dependent pair)
abbrev Column := (t : Ty) × Array t.denote

def Column.size (c : Column) : Nat := c.2.size

-- each value as text (matching on the code fixes the array's type)
def Column.strs : Column → Array String
  | ⟨.int,   d⟩ => d.map toString
  | ⟨.float, d⟩ => d.map toString
  | ⟨.bool,  d⟩ => d.map fun b => if b then "1b" else "0b"
  | ⟨.char,  d⟩ => d.map fun c => "\"" ++ c.toString ++ "\""
  | ⟨.sym,   d⟩ => d
  | ⟨.str,   d⟩ => d.map fun s => "\"" ++ s ++ "\""


-- an atom: a type code and one value of that type (q: an atom carries its type)
abbrev Atom := (t : Ty) × t.denote

def Atom.str : Atom → String
  | ⟨.int,   v⟩ => toString v
  | ⟨.float, v⟩ => toString v
  | ⟨.bool,  v⟩ => if v then "1b" else "0b"
  | ⟨.char,  v⟩ => "\"" ++ v.toString ++ "\""
  | ⟨.sym,   v⟩ => v
  | ⟨.str,   v⟩ => "\"" ++ v ++ "\""

instance : Repr Atom := ⟨fun a _ => a.str⟩

-- element i of a column, as an atom (none if out of range)
def Column.get? (c : Column) (i : Nat) : Option Atom :=
  c.2[i]?.map fun v => ⟨c.1, v⟩

-- a q dictionary: keys and values of equal length, carried as a proof
structure Dict (κ ν : Type) where
  keys    : Array κ
  vals    : Array ν
  size_eq : keys.size = vals.size

namespace Dict

-- checked construction: the `if h :` turns the test into the proof
def mk? (keys : Array κ) (vals : Array ν) : Option (Dict κ ν) :=
  if h : keys.size = vals.size then some ⟨keys, vals, h⟩ else none

-- d k: the value for the first matching key. The key's position is a Fin
-- over keys; size_eq turns it into a valid position in vals -- no bounds check.
def find? [BEq κ] (d : Dict κ ν) (k : κ) : Option ν :=
  match d.keys.finIdxOf? k with
  | some i => some d.vals[i.cast d.size_eq]
  | none   => none

end Dict

-- a q table: flip of a column dictionary
structure Table where
  dict  : Dict String Column
  nrows : Nat

-- build from (name, column) pairs; refuse columns of unequal length
def Table.ofCols? (cs : Array (String × Column)) : Option Table :=
  let n := match cs[0]? with
    | some (_, c) => c.size
    | none        => 0
  if cs.all (·.2.size == n) then
    some ⟨⟨cs.map (·.1), cs.map (·.2), by simp⟩, n⟩
  else none

def Table.cols (t : Table) : Array String := t.dict.keys          -- q: cols t

def Table.col? (t : Table) (name : String) : Option Column :=     -- q: t name
  t.dict.find? name

-- typed access: only returns the array if the column really has type ty.
-- h : c.1 = ty is the proof that lets Lean reuse the array at the new type.
def Table.getCol? (t : Table) (name : String) (ty : Ty) : Option (Array ty.denote) :=
  match t.col? name with
  | some ⟨cty, d⟩ => if h : cty = ty then some (h ▸ d) else none
  | none          => none

-- row i as a dictionary name -> atom (q: t i is a dictionary of mixed types)
def Table.row? (t : Table) (i : Nat) : Option (Dict String Atom) := do
  let vals ← t.dict.vals.mapM (·.get? i)    -- none if any column lacks element i
  Dict.mk? t.dict.keys vals

-- q-style display
def Table.render (t : Table) : String :=
  let cols := (t.dict.keys.zip (t.dict.vals.map Column.strs)).toList
  let width : List Nat := cols.map fun (nm, vs) => vs.foldl (fun m s => max m s.length) nm.length
  let pad (s : String) (w : Nat) : String := s ++ "".pushn ' ' (w - s.length)
  let line (cells : List String) : String :=
    " ".intercalate ((cells.zip width).map fun (s, w) => pad s w)
  let header := line (cols.map (·.1))
  let rows := (List.range t.nrows).map fun i => line (cols.map fun (_, vs) => vs.getD i "")
  "\n".intercalate (header :: "".pushn '-' header.length :: rows)

instance : ToString Table := ⟨Table.render⟩

end QTable

open QTable

-- a subset of UNI (ReferenceTables.q)
def uni : Table := (Table.ofCols? #[
  ("id",    ⟨.sym,  #["KO_KAI", "KHO_KHAI", "NGO_NGU", "NO_NU", "YO_YAK", "WO_WAEN", "O_ANG",
                      "SARA_A", "MAI_HAN_AKAT", "SARA_AA", "SARA_I", "SARA_U", "SARA_E",
                      "MAIYAMOK", "MAI_EK", "MAI_TRI", "THANTHAKHAT"]⟩),
  ("ord",   ⟨.int,  #[1, 2, 7, 25, 34, 39, 45, 48, 49, 50, 52, 56, 64, 70, 72, 74, 76]⟩),
  ("glyph", ⟨.char, #['ก', 'ข', 'ง', 'น', 'ย', 'ว', 'อ', 'ะ', 'ั', 'า', 'ิ', 'ุ', 'เ', 'ๆ', '่', '๊', '์']⟩),
  ("typ",   ⟨.char, #['c', 'c', 'c', 'c', 'y', 'w', 'o', 'v', 'v', 'v', 'v', 'v', 'a', 'p', 't', 't', 'x']⟩),
  ("pos",   ⟨.sym,  #["", "", "", "", "", "", "", "post", "sup", "post", "sup", "sub", "pre",
                      "", "sup", "sup", "sup"]⟩),
  ("break", ⟨.sym,  #["", "", "", "", "", "noclose", "noclose", "end", "notend", "", "", "", "beg",
                      "", "", "", ""]⟩)
  ]).getD ⟨⟨#[], #[], rfl⟩, 0⟩

#eval IO.println uni
#eval uni.cols                                    -- q: cols uni
#eval uni.nrows                                   -- q: count uni
#eval (uni.getCol? "ord" .int)                    -- some #[1, 2, 7, ...]
#eval (uni.getCol? "ord" .sym).isSome             -- false: ord is not a symbol column
#eval (uni.getCol? "nope" .int).isSome            -- false: no such column
#eval (uni.row? 2).map (fun r => r.keys.zip r.vals)  -- q: uni 2
#eval do let r ← uni.row? 2; r.find? "ord"            -- q: (uni 2)`ord
#eval (uni.row? 99).isSome                        -- false: out of range

-- a typed row for UNI: a Lean structure, defined once for this schema
structure UniRow where
  id    : String
  ord   : Int
  glyph : Char
  typ   : Char
  pos   : String
  brk   : String          -- `break` is a Lean keyword
  deriving Repr

-- fill it from the table: each field checked against its column's type
def UniRow.of? (t : Table) (i : Nat) : Option UniRow := do
  let id    ← (← t.getCol? "id"    .sym)[i]?
  let ord   ← (← t.getCol? "ord"   .int)[i]?
  let glyph ← (← t.getCol? "glyph" .char)[i]?
  let typ   ← (← t.getCol? "typ"   .char)[i]?
  let pos   ← (← t.getCol? "pos"   .sym)[i]?
  let brk   ← (← t.getCol? "break" .sym)[i]?
  return { id, ord, glyph, typ, pos, brk }

#eval UniRow.of? uni 2
#eval (UniRow.of? uni 2).map (·.ord + 1)      -- a real Int: arithmetic works

namespace QTable

-- a row type that knows its table shape: read row i, and turn rows into columns
class TableRow (ρ : Type) where
  get?   : Table → Nat → Option ρ
  toCols : Array ρ → Array (String × Column)

-- q: a table seen as a list of rows (none if any row does not conform)
def Table.rows? [TableRow ρ] (t : Table) : Option (Array ρ) :=
  (Array.range t.nrows).mapM (TableRow.get? t)

-- q: a list of conforming rows seen as a table
def Table.ofRows [TableRow ρ] (rs : Array ρ) : Option Table :=
  Table.ofCols? (TableRow.toCols rs)

end QTable

instance : TableRow UniRow where
  get? := UniRow.of?
  toCols rs := #[
    ("id",    ⟨.sym,  rs.map (·.id)⟩),
    ("ord",   ⟨.int,  rs.map (·.ord)⟩),
    ("glyph", ⟨.char, rs.map (·.glyph)⟩),
    ("typ",   ⟨.char, rs.map (·.typ)⟩),
    ("pos",   ⟨.sym,  rs.map (·.pos)⟩),
    ("break", ⟨.sym,  rs.map (·.brk)⟩) ]

-- table -> rows
#eval (uni.rows? : Option (Array UniRow)).map (·.size)          -- some 16
-- rows -> table, from a list of row literals
def tones : Array UniRow := #[
  { id := "MAI_EK",  ord := 72, glyph := '่', typ := 't', pos := "sup", brk := "" },
  { id := "MAI_THO", ord := 73, glyph := '้', typ := 't', pos := "sup", brk := "" },
  { id := "MAI_TRI", ord := 74, glyph := '๊', typ := 't', pos := "sup", brk := "" },
  { id := "MAI_CHATTAWA", ord := 75, glyph := '๋', typ := 't', pos := "sup", brk := "" } ]
#eval (Table.ofRows tones).map toString |>.getD "" |> IO.println
-- round trip: table -> rows -> table gives the same table
#eval do
  let rs : Array UniRow ← uni.rows?
  let t ← Table.ofRows rs
  return toString t == toString uni                              -- some true

  -- position of the first row whose column `name` (of type ty) equals v
def QTable.Table.idxOf? (t : QTable.Table) (name : String) (ty : QTable.Ty) [BEq ty.denote]
    (v : ty.denote) : Option Nat := do
  let col ← t.getCol? name ty
  col.idxOf? v

def UniRow.byId? (t : Table) (id : String) : Option UniRow :=
  t.idxOf? "id" .sym id >>= UniRow.of? t

def UniRow.byGlyph? (t : Table) (g : Char) : Option UniRow :=
  t.idxOf? "glyph" .char g >>= UniRow.of? t

#eval UniRow.byId? uni "SARA_AA"
#eval UniRow.byId? uni "NO_NU"
#eval UniRow.byGlyph? uni 'ๆ'
#eval UniRow.byGlyph? uni 'x'
