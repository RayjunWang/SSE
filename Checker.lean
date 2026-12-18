import SSE
import Lean.Data.Json

/-! JSON wrapper for the proved primitive recursive word checker.
The proof is about the decoded natural numbers, not the JSON parser. -/

set_option autoImplicit false
open Lean WilliamsSSE WilliamsSSE.Checks

def parseCode : Json → Except String Code
  | .arr #[n,xs] => return (← fromJson? n, ← fromJson? xs)
  | _ => throw "a code must be [order, entries]"

def parseFactor : Json → Except String Factor
  | .arr #[n,xs,ys] => return (← fromJson? n, ← fromJson? xs, ← fromJson? ys)
  | _ => throw "a factor must be [new order, forward entries, reverse entries]"

def checkJson (s : String) : Except String Bool := do
  let j ← Json.parse s
  let .arr #[a,b] ← j.getObjVal? "input" | throw "expected two input codes"
  let .arr steps ← j.getObjVal? "word" | throw "expected an array of steps"
  let p := (← parseCode a, ← parseCode b)
  let w ← steps.toList.mapM parseFactor
  return accepts p w

def main (args : List String) : IO UInt32 := do
  let s ← match args with
    | [] => (← IO.getStdin).readToEnd
    | [path] => IO.FS.readFile path
    | _ =>
      IO.eprintln "usage: lake env lean --run Checker.lean [certificate.json]"
      return 2
  match checkJson s with
  | .ok true => IO.println "valid"; return 0
  | .ok false => IO.eprintln "invalid word"; return 1
  | .error e => IO.eprintln s!"invalid input: {e}"; return 2
