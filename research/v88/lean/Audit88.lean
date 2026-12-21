import V88.One
import V88.Relay
import V88.Six
import Lean

open Lean Elab Command in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let files := env.header.moduleNames.filter fun n => (`V88).isPrefixOf n
  let expected := (← System.FilePath.readDir "V88").filter fun entry =>
    entry.path.extension == some "lean"
  for file in expected do
    let mod := Name.str `V88 (file.path.fileStem.getD "")
    unless files.contains mod do throwError m!"Missing module {mod}"
  logInfo m!"Found {files.size} V88 modules"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`V88).isPrefixOf env.header.moduleNames[idx]! do continue
    match ci with
    | .axiomInfo _ => throwError m!"New axiom {n}"
    | .thmInfo _ =>
      count := count + 1
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do throwError m!"Disallowed {ax} in {n}"
    | _ => pure ()
  if count == 0 then throwError "No V88 theorems found"
  logInfo m!"Audited {count} theorem declarations including generated lemmas"

#check V88.One.sides
#print axioms V88.One.sides
#check V88.One.match_sides
#print axioms V88.One.match_sides
#check V88.One.one_placement
#print axioms V88.One.one_placement
#check V88.Relay.upper
#print axioms V88.Relay.upper
#check V88.Relay.upperAAC
#print axioms V88.Relay.upperAAC
#check V88.Relay.six_relay
#print axioms V88.Relay.six_relay
#check V88.Relay.right_angle
#print axioms V88.Relay.right_angle
