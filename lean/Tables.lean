import Carrier

/- Export only the finite operation tables for comparison with the
   independent description by pairs. The proof imports no export code. -/
open Compact

def emit (tag : String) (u : K → K) : IO Unit := do
  let values := (List.finRange 33).map (fun k => toString (u k).val)
  IO.println (String.intercalate "," (tag :: values))

def main : IO Unit := do
  for s in [false, true] do
    let p := if s then "R" else "L"
    emit (p ++ "_retract") (fun z => put s (read s z))
    emit (p ++ "_box") (fun z => name (box s (read s z)))
    for d in List.finRange 6 do
      emit (p ++ "_shift" ++ toString d.val) (fun z => letter s (shift d (sample s z)))
  emit "top" (fun z => letter false (top (box false (read false z))))
  for i in List.finRange 33 do
    emit ("g" ++ toString i.val) (g i)
