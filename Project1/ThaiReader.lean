import Project1.ParserCombinator
import Project1.Table

open ThaiParser
open QTable

#eval uni
#eval UniRow.byId? uni "SARA_AA"
#eval UniRow.byGlyph? uni 'ๆ'
#eval UniRow.byGlyph? uni 'x'

--def Fail ( msg : String ) ( strm : Stream ) : Stream  := fail strm msg

def mkTagTh ( pref : String ) ( strm : Stream) ( toks : Tokens ) : Stream :=
  let pref' := pref ++ "_"
  let stamped := toks.map (
    fun ch =>
      match UniRow.byGlyph? uni ch with
      | none => pref' ++ "0"
      | some urow => pref' ++ toString urow.ord )
  { strm with  tag := stamped }


def pChTh ( pref : String )( c : Char) : Parser := satisfy ( . == c ) (mkTagTh pref)

def pId ( pref : String ) ( id : String) : Parser :=
  match UniRow.byId? uni id with
  | none =>
    dbg_trace s!"Invalid Thai character id: {id}"
    fail s!"Invalid Thai chacter id: {id}"
  | some urow => pChTh pref urow.glyph

def chkTyp ( typ : Char ) ( c : Char ): Bool :=
  match UniRow.byGlyph? uni c with
  | none => false
  | some urow => urow.typ == typ

def chkTyps ( typs : List Char ) ( c : Char ) := List.or (typs.map (fun typ => chkTyp typ c))

def pTyp ( pref : String ) ( typ : Char) : Parser := satisfy (chkTyp typ) (mkTagTh pref)
def pTyps ( pref : String ) ( typs : List Char) : Parser := satisfy (chkTyps typs) (mkTagTh pref)

def pT := pTyp "t" 't'
def pFC := pTyp "fc" 'c'

def pIC := pTyps "ic" ['c', 'z']
def pV := pId "v"

#eval UniRow.byId? uni "NO_NU"

def pSARA_AAA := pId "v" "SARA_AAA"  -- invalid character id
#eval pSARA_AAA (mkStream "กิ่ง")

def pKO_KAI := pId "ic" "KO_KAI"
def pSARA_I := pId "v" "SARA_I"
def pSARA_AA := pId "v" "SARA_AA"
def pNO_NU := pId "fc" "NO_NU"
def Gin := mkStream "กิน"
def Gaa := mkStream "ก่า"

def IC_V := choice [
   sequence [ pIC, pV "SARA_I", opt pT],
   sequence [ pIC, opt pT, pV "SARA_AA"]
]

#eval sequence [ pKO_KAI, pSARA_I, pNO_NU ] Gin
#eval sequence [ pIC, pV "SARA_I", pFC ] Gin
#eval sequence [ pIC, pT, pV "SARA_AA"] Gaa
#eval IC_V Gin
#eval IC_V Gaa
#eval IC_V (mkStream "กิ่ง")
