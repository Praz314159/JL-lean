import Lake
open Lake DSL

package "Talon" where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,            -- pretty-prints `fun a ↦ b`
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, false⟩,
    ⟨`maxSynthPendingDepth, (3 : Nat)⟩
  ]

-- Public umbrella library. `import Talon` pulls in the full modular projection foundation
-- (dense JL, flat & composed KN, Bin1 / Bin1^(2) bounds, SisFloor, and asymptotic scaling).
@[default_target]
lean_lib «Talon» where

-- Research-facing target statements (`Talon/Research/`). Built in CI so it catches API regressions,
-- but excluded from the public umbrella `Talon.lean` so downstream `import Talon` stays lean.
@[default_target]
lean_lib «Talon.Research» where
  roots := #[`Talon.Research.Conjecture, `Talon.Research.Harness, `Talon.Research.GrindPass]

-- Concrete-instance examples (`Talon/Examples/`). Same reasoning as Research above.
@[default_target]
lean_lib «Talon.Examples» where
  roots := #[`Talon.Examples.Concrete]

-- `#eval` / `native_decide` smoke tests (`Talon/Tests/`) — the only place `native_decide` is allowed.
@[default_target]
lean_lib «Talon.Tests» where
  roots := #[`Talon.Tests.Smoke]

require "leanprover-community" / mathlib @ git "v4.31.0"
