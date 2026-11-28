import Lean

/-! Appended after the complete list of CoPDot module imports by check.py. -/
open Lean Elab Command

private def nonSafe (ci : ConstantInfo) : Bool :=
  ci.isUnsafe || match ci with
    | .defnInfo d => d.safety != .safe
    | _ => false

run_cmd do
  let some manifest ← IO.getEnv "COPDOT_CENSUS_MODULES"
    | throwError "Set the module manifest by running lean/Coercions/CoPDot/validation/check.py"
  let modules := ((← IO.FS.readFile manifest).splitOn "\n").filterMap fun s =>
    if s.isEmpty then none else some s.toName
  let selected : Std.HashSet Name := .ofList modules
  let env ← getEnv
  for m in modules do
    unless env.header.moduleNames.contains m do throwError "Missing compiled CoPDot module {m}"
  let mut roots : Array Name := #[]
  let mut auxiliary := 0
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless selected.contains env.header.moduleNames[i]! do continue
    if let .axiomInfo _ := ci then throwError "Project axiom {n}"
    if nonSafe ci then
      match n with
      | .str parent "_unsafe_rec" =>
        let some (.defnInfo d) := env.find? parent | throwError "Missing safe definition for {n}"
        unless d.safety == .safe do throwError "Non-safe parent for {n}"
        auxiliary := auxiliary + 1
      | _ => throwError "Non-safe project declaration {n}"
    else roots := roots.push n

  let mut todo := roots.map fun n => (n, n)
  let mut seen : Std.HashSet Name := {}
  while !todo.isEmpty do
    let (n, root) := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Missing dependency {n} of {root}"
    if nonSafe ci then throwError "Non-safe dependency {n} of {root}"
    if let .axiomInfo _ := ci then
      unless n == `propext || n == `Quot.sound do throwError "Unexpected axiom {n} reached from {root}"
    if let .inductInfo info := ci then
      for x in info.ctors do todo := todo.push (x, root)
    for x in ci.type.getUsedConstants ++ (ci.value?.map (·.getUsedConstants)).getD #[] do
      todo := todo.push (x, root)

  let collect : Lean.CollectAxioms.M Unit := do
    for n in roots do Lean.CollectAxioms.collect n
  let (_, state) := (collect.run env).run {}
  unless state.axioms.all (fun n => n == `propext || n == `Quot.sound) do
    throwError "Unexpected axioms from the kernel-environment collector {state.axioms}"
  logInfo s!"CoPDot census: {modules.length} modules, {roots.size} safe declarations, {auxiliary} compiler auxiliaries, {seen.size} declarations in the safe closure. Axioms {state.axioms}."
