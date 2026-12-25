/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.RoKoko
import Talon.Regime

/-!
# Concrete BS23 parameter instance

The fully-specified parameter set proven in BS23 Lemmas 4.1/4.2 and adopted by RoKoko Lemma 5 at
`κ = 2⁻¹²⁸`: `n_rp = 256`, `[α_rp, β_rp] = [√30, √337]` (ℓ₂-norm ratio), `b = 125`. Exposed as a
`Params` value plus the concrete `Lemma5_*` claims it instantiates. In the `Talon.Examples` library
(built in CI, not in `import Talon`).

**Stability: concrete parameters; the discharging Lean proof still depends on the assumed analytic
inputs** (`Talon.Analytic.BerryEsseenHyp`). Tagged `Talon.JLRegime.concrete`.
-/

namespace Talon.Examples

/-- The BS23 / RoKoko concrete parameters at `κ = 2⁻¹²⁸`: norm-ratio window `[√30, √337]`. -/
noncomputable def bs23Params : Talon.Params :=
  { n := 256, α := Real.sqrt 30, β := Real.sqrt 337, b := 125 }

/-- Target failure probability for the concrete instance, `κ = 2⁻¹²⁸`. -/
noncomputable def kappa128 : ℝ := (2 : ℝ) ^ (-(128 : ℤ))

/-- The concrete norm-preservation claim (BS23 Lemma 4.1) is an instance of the N1 target. -/
def concreteNormPreservation : Prop := Talon.Lemma5_NormPreservation kappa128

/-- The concrete mod-q soundness claim (BS23 Lemma 4.2) is an instance of the N2 target. -/
def concreteModqSoundness : Prop := Talon.Lemma5_ModqSoundness kappa128 (q := 2 ^ 32)

/-- The regime tag for the concrete instance: `concrete`. -/
def concreteRegime : Talon.JLRegime := Talon.JLRegime.concrete

end Talon.Examples
