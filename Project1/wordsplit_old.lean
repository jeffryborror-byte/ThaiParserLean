import Project1.Master

namespace Thai

def isWord (m : Master)( w : String ) : Bool := m.contains w

-- every word the text starts with, longest first, each with what is `left after it
def candidates (text : List Char) : List (String × List Char) :=
  let rec fndnext (provw:String) (text:List Char) ( acc: List (String × List Char) ) : List (String × (List Char)) :=
    match text with
    | []          => acc
    | c :: remain =>
      let provw' := provw ++ c.toString
      if isWord master provw' then fndnext provw' remain ((provw', remain) :: acc) else fndnext provw' remain acc
  fndnext "" text []

#eval candidates "ปากขอ".toList
--#eval candidates' "ปากขอ".toList 0

abbrev Tokens := List Char

def candidatesA (text : Tokens) : List (Tokens × Tokens) :=
  let rec loop (provw: Tokens) (text:Tokens) (acc: List (Tokens × Tokens)) : List (Tokens × Tokens) :=
    match text with
    | []          => acc
    | c :: remain =>
      let provw' := List.append provw [c]
      if isWord master (String.ofList provw') then
         loop provw' remain ((provw', remain) :: acc)
      else loop provw' remain acc
  loop [] text []

#eval candidatesA "ปากขอ".toList
#eval "ปากขอ".toList.toString

def splitA (text :Tokens) :  List (String × Option (Array SyllRow )) :=
  let rec loop (remCt : Nat) (cands : List (Tokens × Tokens)) (acc : List (Tokens × Tokens)) :  List (Tokens × Tokens) :=
    let pickCand (cand : Tokens ×Tokens) : Option (List (Tokens × Tokens)) :=
      if cand.snd.length == 0 then some (cand :: acc)
      else if cand.snd.length < remCt then
        match loop cand.snd.length (candidatesA cand.snd) (cand :: acc) with
        | [] => none
        | res => some res
      else none
    match cands.findSome? pickCand with | none => [] | some res => res
let r := loop text.length (candidatesA text) []
r.reverse.map (fun pr => ((String.ofList pr.fst), Master.sylls? master (String.ofList pr.fst)))



#eval candidatesA "ปา".toList
#eval splitA "ปา".toList
#eval candidatesA "มันมัน".toList
#eval splitA "มันมัน".toList
#eval candidatesA "ปาปา".toList
#eval splitA "ปาปา".toList
#eval candidatesA "ปากขอ".toList
#eval splitA "ปากขอ".toList

#eval candidatesA "มันปา".toList
#eval splitA "มันปา".toList
#eval candidatesA "ปากขอปากขอ".toList
#eval splitA "ปากขอปากขอ".toList
#eval candidatesA "ปปป".toList
#eval splitA "มันปปป".toList

#eval splitA "ทุกวันจันทร์ถึงวันศุกร์เราตื่นเช้าและอาบน้ำ".toList






def candidates' (provw:String) (toks:List Char) ( acc: List (String × List Char × Array SyllRow)) :  List (String × List Char × Array SyllRow) :=
  match toks with
  | []          => acc
  | c :: remain =>
    let provw' := provw ++ c.toString
    match Master.sylls? master provw' with
    | none =>  candidates' provw' remain acc
    | some mrow =>  candidates' provw' remain ((provw', remain, mrow) :: acc)

def execCand' (toks:List Char) := candidates' "" toks []

#eval execCand' "ปากขอ".toList
#eval execCand' "มันปปป".toList

def candidates'' (provw:String) (toks:List Char) ( acc: List (String × List Char)) :  List (String × List Char) :=
  match toks with
  | []          => acc
  | c :: remain =>
    let provw' := provw ++ c.toString
    match Master.sylls? master provw' with
    | none =>  candidates'' provw' remain acc
    | some _ =>  candidates'' provw' remain ((provw', remain) :: acc)

def execCand'' (toks:List Char) := candidates'' "" toks []

#eval execCand'' "ปากขอ".toList
#eval execCand'' "มันปปป".toList


def nextLevelCands'  (baseCands : List (String × List Char × Array SyllRow)) :  List (String × List Char × Array SyllRow) :=
  match baseCands with
  | [] => baseCands
  | baseCand1 :: _ =>
    let nextCands := candidates' "" (match baseCand1 with |(_,toks,_) => toks) []
    List.append nextCands baseCands

def nextLevelCands''  (baseCands : List (String × List Char)) :  List (String × List Char) :=
  match baseCands with
  | [] => baseCands
  | baseCand1 :: _ =>
    let nextCands := candidates'' "" (match baseCand1 with |(_,toks) => toks) []
    List.append nextCands baseCands

def nextLevelCands'''  (baseCand : (String × List Char)) : List (String × List Char) :=
   candidates'' "" (match baseCand with |(_,toks) => toks) []


#eval execCand'' "มันมัน".toList
#eval nextLevelCands'' (execCand'' "มันมัน".toList)
#eval execCand'' "ปาปา".toList
#eval nextLevelCands'' (execCand'' "ปาปา".toList)
#eval (nextLevelCands'' (execCand'' "ปาปา".toList)).length
#eval (execCand'' "มันปปป".toList).length
#eval (nextLevelCands'' (execCand'' "มันปปป".toList))


/-
def split ( cands : List (String × List Char)) : List (Array SyllRow) :=
  let rec getSylls ( cands : List (String × List Char)) (acc: List (Array SyllRow) ) :  List (Array SyllRow) :=
    match cands with
    | []           => acc
    | (wd, remain) :: rest =>
        let sylls := Master.sylls? master wd
        match sylls with
        | none  => getSylls rest []
        | some mrow => getSylls (candidates remain) (mrow ::acc)
  getSylls cands []
-/

def split' (word : String) : List (String × List Char × Array SyllRow)  :=
  let rec getSylls (fuel: Nat) ( cands : List (String × List Char × Array SyllRow)) (acc: List (String × List Char × Array SyllRow) ) :  List (String × List Char × Array SyllRow) :=
    dbg_trace s!"entry cands count {cands.length} "
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match cands with
      | []                        =>
        dbg_trace s!"shoudn't happen: cand []"
        acc
      | endRow@(_, [], _) :: _     =>
             dbg_trace s!"full text captured, so done"
            endRow :: acc
      | [_]        =>
           dbg_trace s!" no word match found; no fallback candidates "
           cands       -- return the last matching level with leftOver toks
      | (_, remain, rows) :: rest =>
        dbg_trace s!"there is at least one cadidte with non empty remain"
        let nextCands := nextLevelCands' cands
        dbg_trace s!"remain: {remain} count rest: {rest.length} count nextCands: {nextCands.length}"
        if nextCands.length == cands.length  then
          dbg_trace s!"no progress; back off one level"
          getSylls fuel' rest acc.tail
        else
          dbg_trace "go up a level"
          getSylls fuel' (nextLevelCands' cands)  ((word, [], rows) :: acc)
  getSylls word.length (execCand' word.toList) []

def split'' (word : String) : List (String × List Char × Option (Array SyllRow))  :=
  let rec getSylls (fuel: Nat) ( cands : List (String × List Char)) (acc: List (String × List Char) ) :  List (String × List Char) :=
    dbg_trace s!"entry cands count {cands.length} "
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match cands with
      | []                        =>
        dbg_trace s!"shoudn't happen: cand []"
        acc
      | endRow@(_, []) :: _     =>
             dbg_trace s!"full text captured, so done"
            endRow :: acc
      | [_]        =>
           dbg_trace s!" no word match found; no fallback candidates "
           cands       -- return the last matching level with leftOver toks
      | (_, remain) :: rest =>
        dbg_trace s!"there is at least one cadidte with non empty remain"
        let nextCands := nextLevelCands'' cands
        dbg_trace s!"remain: {remain} count rest: {rest.length} count nextCands: {nextCands.length}"
        if nextCands.length == cands.length  then
          dbg_trace s!"no progress; back off one level"
          getSylls fuel' rest acc.tail
        else
          dbg_trace "go up a level"
          getSylls fuel' (nextLevelCands'' cands)  ((word, []) :: acc)
  let words := getSylls word.length (execCand'' word.toList) []
  words.map (fun wrd => (wrd.fst, wrd.snd,(Master.sylls? master wrd.fst)))

def split''' (word : String) : List (String × List Char × Option (Array SyllRow))  :=
  let rec getSylls (fuel: Nat) ( cands : List (String × List Char)) (acc: List (String × List Char) ) :  List (String × List Char) :=
    dbg_trace s!"entry cands count {cands.length} "
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match cands with
      | []                        =>
        dbg_trace s!"shoudn't happen: cand []"
        acc
      | endRow@(_, []) :: _     =>
             dbg_trace s!"full text captured, so done"
            endRow :: acc
      | [_]        =>
           dbg_trace s!" no word match found; no fallback candidates "
           cands       -- return the last matching level with leftOver toks
      | (_, remain) :: rest =>
        dbg_trace s!"there is at least one cadidte with non empty remain"
        let nextCands := candidates'' "" remain []
--        dbg_trace s!"remain: {remain} count rest: {rest.length} count nextCands: {nextCands.length}"
        match nextCands with
        | [] => getSylls fuel' rest acc.tail
        | _ => getSylls fuel' nextCands ((word, []) :: acc)
  let words := getSylls word.length (execCand'' word.toList) []
  words.map (fun wrd => (wrd.fst, wrd.snd,(Master.sylls? master wrd.fst)))

def splitM (word : String) : List (String × List Char × Option (Array SyllRow))  :=
  let rec splitWord (fuel: Nat) ( cands : List (String × List Char)) (acc: List (String × List Char) ) :  List (String × List Char) :=
    dbg_trace s!"entry cands count {cands.length} "
    match fuel with
    | 0 => acc
    | fuel' + 1 =>
      match cands with
      | []                        =>
        dbg_trace s!"shoudn't happen: cand []"
        acc
      | endRow@(_, []) :: _     =>
             dbg_trace s!"full text captured, so done"
            endRow :: acc
      | [_]        =>
           dbg_trace s!" no word match found; no fallback candidates "
           cands       -- return the last matching level with leftOver toks
      | (_, remain) :: rest =>
        dbg_trace s!"there is at least one cadidte with non empty remain"
        let nextCands := candidates'' "" remain []
--        dbg_trace s!"remain: {remain} count rest: {rest.length} count nextCands: {nextCands.length}"
        match nextCands with
        | [] => splitWord fuel' rest acc.tail
        | _ => splitWord fuel' nextCands ((word, []) :: acc)
  let words := splitWord word.length (execCand'' word.toList) []
  words.map (fun wrd => (wrd.fst, wrd.snd,(Master.sylls? master wrd.fst)))

#eval split' "ปากขอปากขอ"
#eval split' "ปากขอ"
#eval (split' "ปากของมัน")
#eval (split''' "ปา") -- ok
#eval (split''' "ปาปา")
#eval (split' "ของมัน")
#eval (split' "ของมันของมัน")
#eval (split' "ปปป")
#eval (split''' "มันปปป") -- gaarbagwe after legit word
#eval (split' "มัน") -- ok
#eval (split' "มันปา") -- ok
#eval (split' "มันมัน") -- ok
#eval (execCand' "ปาปา".toList)
#eval (execCand' "ของมันของมัน".toList).length
#eval (execCand' "ของมัน".toList)
#eval (execCand' "ปากขอปากขอ".toList).length
#eval (execCand' "ปากขอ".toList)
#eval execCand' "ของมัน".toList
#eval (execCand' "ปา".toList)
#eval (execCand' "ปป".toList)
#eval (execCand' "ปาปป".toList)
#eval (execCand' "ปากของมัน".toList)
#eval execCand' "มัน".toList
#eval execCand' "มันมัน".toList
#eval execCand' "ปปป".toList

#eval ("1" ++ toString 42).toNat?

#eval Master.sylls? master "ปากขอ"



#eval candidates "ปากของมัน".toList

#eval isWord master "ปากขอ"

#eval  candidates "ปา".toList

--[( "ปา", ['ป ', 'า'])]

-- a small dictionary to try it on
def toy := ["ปา", "ปาก", "ปากขอ", "ของ", "มัน"]

--#eval candidates toy.contains "ปากของมัน".toList

end Thai


def parseFirstEven (xs : List Nat) : Option String :=
  xs.findSome? fun x =>
    if x % 2 == 0 then
      some s!"Found even: {x}"
    else
      none

#eval parseFirstEven [1, 3, 4, 6]
#eval parseFirstEven [1, 3, 5]
#eval parseFirstEven []
