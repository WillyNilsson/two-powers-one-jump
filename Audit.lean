import Lean
import Extensions.Exact

/-! Inspect the environment loaded from the compiled project. Run separately
from the proofs. No status is inferred by searching the log for proof names. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let authored := mod.toString.startsWith "Extensions."
    if !(authored || mod.toString.startsWith "OAI.NumberTheory.SingleFold.") then continue
    for name in data.constNames do
      let some info := env.find? name | throwError "Cannot inspect {name}"
      if let .axiomInfo _ := info then throwError "Local axiom {name}"
      let axs ← collectAxioms name
      for ax in axs do
        unless [`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Disallowed dependency {ax} in {name}"
      unless authored && info.isTheorem do continue
      -- All projections and generated simplification lemmas were audited
      -- above. They do not count as authored theorem statements.
      if env.isProjectionFn name || name.isInternal || isPrivateName name then continue
      if isReservedName env name then continue
      -- A Prop-valued inductive can export a recursor as a theorem.
      -- Its dependencies have already passed the same audit above.
      if let .str parent "brecOn" := name then
        if let some (.inductInfo _) := env.find? parent then continue
      if let .str parent "congr_simp" := name then
        if env.contains parent then continue
      -- Lean generates constructor injectivity and size lemmas for data
      -- structures. Keep the dependency audit, omit only those derived rows.
      if let .str parent suffix := name then
        if suffix ∈ ["inj", "injEq", "sizeOf_spec"] then
          if let some (.ctorInfo _) := env.find? parent then continue
      let typ ← liftTermElabM do
        let fmt ← Meta.ppExpr info.type
        return fmt.pretty 100
      let row := Json.mkObj [
        ("module", toJson mod.toString),
        ("name", toJson name.toString),
        ("statement", toJson typ),
        ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
      IO.println ("AUDIT " ++ row.compress)
      count := count + 1
  if count == 0 then throwError "No public theorem found"
  IO.println s!"TOTAL {count}"

run_cmd do
  let name := `Matveev.matveev_rat'
  let some info := (← getEnv).find? name | throwError "Missing Matveev declaration"
  unless info.isTheorem do throwError "Expected a proved theorem at {name}"
  let axs ← collectAxioms name
  let row := Json.mkObj [
    ("name", toJson name.toString),
    ("axioms", toJson ((axs.map Name.toString).qsort (· < ·)))]
  IO.println ("DEPENDENCY " ++ row.compress)
