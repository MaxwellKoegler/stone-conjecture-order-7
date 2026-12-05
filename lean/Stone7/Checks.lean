/-
Copyright (c) 2026 Maxwell Koegler. All rights reserved.
Released under Apache 2.0 license.

The three finite checks (Propositions 7.5, 7.7 and 7.11 of the paper, in the form of the checker
of `Engine.lean`). These are the only uses of `native_decide` in the project: they evaluate the
Boolean function `checkAll` by compiled code and therefore depend on the axiom
`Lean.ofReduceBool` (trust in the Lean compiler), which `#print axioms` reports.
-/
import Stone7.Engine

namespace Stone

/-- Frames of size `4` with `2` extra indices (order `6`). -/
theorem check42 : checkAll 4 2 = true := by native_decide

/-- Frames of size `5` with `2` extra indices (order `7`). -/
theorem check52 : checkAll 5 2 = true := by native_decide

/-- Frames of size `4` with `3` extra indices (order `7`). -/
theorem check43 : checkAll 4 3 = true := by native_decide

end Stone
