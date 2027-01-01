import Project1.Master

namespace Thai

def isWord (m : Master)( w : String ) : Bool := m.contains w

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
