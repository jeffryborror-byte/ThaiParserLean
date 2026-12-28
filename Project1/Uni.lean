import Project1.JsonTable
open Lean (Json FromJson)
namespace Thai

-- one Thai character: a row of UNI (ReferenceTables.q)
structure UniRow where
  id      : String
  ord     : Nat          -- code point minus 0x0E00
  glyph   : Char
  typ     : Char
  typ1    : Char
  pos     : String
  «break» : String       -- a reserved word in Lean, hence the « »
  mascot  : String
  deriving Repr, FromJson

-- q's NONE row has no glyph; in Lean `none` does its job
def notNone (j : Json) : Bool := (j.getObjValAs? String "id").toOption != some "NONE"

-- include_str builds the file into the program, so `uni` is a constant.
-- Lean does not notice when the JSON changes: after a new export, change and
-- save this file (a space will do) to make it read the table again.
def uni : Array UniRow := loadTable UniRow "uni.json" (include_str "../data/uni.json") notNone

def byId?    (id : String) : Option UniRow := uni.find? (·.id == id)
def byGlyph? (c : Char)    : Option UniRow := uni.find? (·.glyph == c)

#guard uni.size == 87              -- a bad file stops the build here
#eval byId? "SARA_AA"
#eval byGlyph? 'ๆ'
#eval byGlyph? 'x'

end Thai
