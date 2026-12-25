/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.Defs

/-!
# Smoke tests for the computable model primitives

`#eval` / `native_decide` oracle checks pinning the behaviour of the computable definitions
(`normInf`, `centeredMod`). In the `Talon.Tests` library — the only place `native_decide` is allowed
(`AGENTS.md`). These backstop refactors of the model defs.
-/

namespace Talon.Tests

/-- `‖(3, -5, 2)‖∞ = 5`. -/
example : Talon.normInf ![(3 : ℤ), -5, 2] = 5 := by native_decide

/-- `‖0‖∞ = 0` (empty/zero vector edge case). -/
example : Talon.normInf ![(0 : ℤ), 0, 0] = 0 := by native_decide

/-- Balanced residue: `10 ≡ 3 (mod 7)`, and `3 ∈ [-3, 3)`. -/
example : Talon.centeredMod 7 10 = 3 := by native_decide

/-- Balanced residue wraps to negative: `5 ≡ -2 (mod 7)`. -/
example : Talon.centeredMod 7 5 = -2 := by native_decide

/-- Balanced residue is `0` on multiples of the modulus. -/
example : Talon.centeredMod 7 14 = 0 := by native_decide

end Talon.Tests
