import Lean.Replay
open Lean

/-- Rebuild the kernel environment from Init and Std, then look up the results there. -/
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let full ← importModules #[{module := `Fibres}] {} 0
  let base ← importModules #[{module := `Init}, {module := `Std}] {} 0
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for (name, ci) in full.constants.toList do
    unless base.contains name do
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected axiom {name}"
      if !ci.isUnsafe && !ci.isPartial then decls := decls.insert name ci
  let rebuilt ← Environment.replay decls base
  let selected := #[`Fibres.actual, `Fibres.formulas, `Fibres.same_as_base, `Fibres.readout, `Fibres.ordinary_iff, `Fibres.rigidity_iff, `Fibres.coded_window, `Fibres.exponential_fibre, `Fibres.primitive_slice]
  for name in selected do
    unless rebuilt.contains name do throw <| IO.userError s!"Missing theorem {name}"
  IO.println s!"Replayed {decls.size} safe total declarations from the project."
  IO.println s!"Verified presence of {selected.size} selected theorems. Project axioms: 0."

