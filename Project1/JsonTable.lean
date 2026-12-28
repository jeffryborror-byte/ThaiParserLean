import Lean.Data.Json
open Lean (Json FromJson fromJson?)
namespace Thai

-- Reading tables exported from q with:  `:name.json 0: enlist .j.j TABLE
-- The structure is the schema: field names and types must match the q columns.
--   structure XRow where ... deriving FromJson

-- JSON has no character type: accept only a string of length one
instance : FromJson Char where
  fromJson? j := do
    let s ← j.getStr?
    match s.toList with
    | [c] => return c
    | _   => .error s!"expected one character, got \"{s}\""

-- read every row as a ρ; the first row that does not fit is reported by number
-- (counting from 0, like q). `keep` can drop rows before they are read.
def readTable (ρ : Type) [FromJson ρ] (text : String)
    (keep : Json → Bool := fun _ => true) : Except String (Array ρ) := do
  let rows ← (← Json.parse text).getArr?
  let mut out := #[]
  for h : i in [0:rows.size] do
    if keep rows[i] then
      match fromJson? rows[i] with
      | .ok r    => out := out.push r
      | .error e => .error s!"row {i}: {e}"
  return out

-- the same for a table built into the program: a bad file is a panic
def loadTable (ρ : Type) [FromJson ρ] (name text : String)
    (keep : Json → Bool := fun _ => true) : Array ρ :=
  match readTable ρ text keep with
  | .ok rows => rows
  | .error e => panic! s!"{name}: {e}"

end Thai
