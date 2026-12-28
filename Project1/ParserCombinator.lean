namespace ThaiParser

abbrev Tokens := List Char

structure Stream where
  succ : Bool
  inp : Tokens
  out : Tokens
  tag : List String
  err : String
  deriving Repr

def mkStream ( strng : String ) : Stream :=
  { succ := true, inp := strng.toList, out := [], tag := [], err := "" }

abbrev Parser := Stream -> Stream

--def fail (strm : Stream) (msg : String) : Stream :=
--  { strm with succ := false, err := msg }

def fail  (msg : String) (strm : Stream) : Stream :=
  { strm with succ := false, err := msg }
def succeed : Parser :=  fun strm => { strm with succ := true, out := [], tag := [] }


def naked ( strm : Stream )  : Stream :=
{ strm with succ:=true, out:=[], tag:=[], err:=""}


def isSuccess ( strm : Stream) : Bool :=
 strm.succ

def isEmpty ( strm : Stream) : Bool :=
  0 == strm.inp.length

abbrev Handler := Stream -> Tokens ->  Stream

def hnil ( strm : Stream) ( toks : Tokens ) : Stream :=
   strm
def mkTag ( pref : String ) ( strm : Stream) ( toks : Tokens ) : Stream :=
  let strtoks := toks.map toString
  let prefixed := strtoks.map (fun s => pref ++ "_" ++ s)
  { strm with  tag := prefixed }

def satisfy (pred : Char → Bool) ( h : Handler ) (strm : Stream) : Stream :=
  match strm.inp with
  | [] => fail "empty input" strm
  | tok :: rest =>
    if pred tok then
      let r := { strm with succ := true, inp := rest, out := [tok]}
      h r [tok]
    else fail  s!"found {tok} that does not satisfy condition" strm

def orElse ( p1 : Parser ) ( p2 : Parser ) ( strm : Stream ): Stream :=
  let r1 := p1 strm
  if isSuccess r1 then r1
  else
    let r2 := p2 strm
    if isSuccess r2 then r2 else fail "no condition met" strm

def mergeOut ( s1 : Stream ) ( s2 : Stream) : Stream :=
  { s2 with out := s1.out ++ s2.out}
def mergeTag ( s1 : Stream ) ( s2 : Stream) : Stream :=
  { s2 with tag := s1.tag ++ s2.tag}

def andThen ( p1 : Parser ) ( p2 : Parser ) ( strm : Stream ) : Stream :=
  let r1 := p1 strm
  if isSuccess r1 then
    let r2 := p2 r1
    if isSuccess r2 then
      let r := mergeOut r1 r2
      mergeTag r1 r
    else fail  "then failed" strm
  else fail  "if failed" strm


def reduce (comb : Parser → Parser → Parser) (identP : Parser) (ps : List Parser) : Parser :=
  ps.foldl comb identP

def choice   : List Parser → Parser := reduce orElse (fail "")
def sequence : List Parser → Parser := reduce andThen succeed

def manyB ( succfl: Bool ) ( p : Parser ) ( strm : Stream) : Stream :=
  loop  p { naked strm with succ := succfl }
where
  loop ( p : Parser) (s : Stream ) : Stream :=
 --     dbg_trace s!"s.succ : {s.succ} r.out: {s.out} s.inp: {s.inp}"
      let r :=  p s
  --    dbg_trace s!"r.succ : {r.succ} r.out: {r.out} r.inp: {r.inp}"
      if isSuccess r then
        let r1 := mergeOut s r
        let r2 := mergeTag s r1
--       dbg_trace s!"r2.succ : {r2.succ} r2.out: {r2.out} r2.inp: {r2.inp}"
--       dbg_trace s!"r2.inp.length : {r2.inp.length} s.inp.length:  {s.inp.length}"
        if r2.inp.length < s.inp.length then  loop  p r2 else s
      else s
  termination_by s.inp.length

def many1 := manyB false
def many := manyB true

def opt ( p : Parser ) : Parser :=
  fun strm =>
    let r := p strm
    if isSuccess r then r else naked strm

end ThaiParser

open ThaiParser

def abc := mkStream "abc"
def aac := mkStream "aac"
def act := mkStream "act"
def bad := mkStream "bad"
def cat := mkStream  "cat"
def dog := mkStream "dog"
def hello := mkStream "สวัสดี"

def pCh ( c : Char) : Parser := satisfy ( . == c ) (mkTag "init")

def pCha := pCh 'a'
def pChb := pCh 'b'
def pChc := pCh 'c'
def pChSO_SUA := pCh 'ส'

def pAs := many pCha
def pAs1 := many1 pCha

#eval pChSO_SUA hello
#eval pCha abc
#eval pCha hello
#eval orElse pCha pChb abc
#eval orElse pChb pChb bad
#eval orElse pChb pChb cat
#eval andThen pCha pChb abc
#eval andThen pCha pChb act
#eval andThen pCha pChb cat
#eval choice [ pCha, pChb, pChc ] abc
#eval choice [ pCha, pChb, pChc ] bad
#eval choice [ pCha, pChb, pChc ] cat
#eval choice [ pCha, pChb, pChc ] dog
#eval sequence [ pCha, pChb, pChc ] abc
#eval sequence [ pCha, pCha, pChc ] bad
#eval sequence [ pCha, pCha, pChc ] act
#eval pAs aac
#eval pAs abc
#eval pAs cat
#eval pAs1 aac
#eval pAs1 abc
#eval pAs1 cat
#eval ( opt pCha ) abc
#eval ( opt pCha ) bad
