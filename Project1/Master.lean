import Project1.JsonTable
import Std.Data.HashMap
open Lean (FromJson)
namespace Thai

-- one syllable of a validated word: a row of SYLLSFULL (masterToLean in export.q)
structure SyllRow where
  index       : Nat
  word        : String
  toks        : List Char
  ipa         : String
  ictoks      : List Char
  icIsClstr   : Option Nat      -- none for digits and single letters
  cclass      : String
  vtoks       : List Char
  isinherent  : Bool
  vlen        : String
  fctoks      : List Char
  fcIsClstr   : Option Nat
  ktoks       : List Char       -- silent letters
  orphtoks    : List Char       -- orphans
  lefttoks    : List Char       -- not analysed
  tnmark      : String
  tnnum       : String
  efftn       : String
  toneexplain : String
  name        : String          -- the rule that matched
  descr       : String          -- the exception, if any
  deriving Repr, FromJson

-- q: `word xgroup SYLLSFULL
abbrev Master := Std.HashMap String (Array SyllRow)

def loadMaster (path : System.FilePath := "data/master.json") : IO Master := do
  match readTable SyllRow (← IO.FS.readFile path) with
  | .ok rows => return rows.groupByKey (·.word)
  | .error e => throw (IO.userError s!"{path}: {e}")

-- the syllables of a word, or none if it is not in the master
def Master.sylls? (m : Master) (word : String) : Option (Array SyllRow) := m[word]?

initialize master : Master ← loadMaster

end Thai


#eval show IO Unit from do
  let m ← Thai.loadMaster
  for w in ["สุขภาพ", "แสดง", "ก่าา"] do
    IO.println s!"{w}: {(m.sylls? w).map (·.map (·.ipa))}"
