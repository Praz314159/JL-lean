/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.Defs

/-!
# The χ characteristic function — `E[cos(tχ)] = cos²(t/2) ≥ 0` (PROVED)

On the support `{-1, 0, 1}` the trigonometric functions of `t·χ` are *polynomials in `χ`*:
`cos(t·χ) = 1 − (1 − cos t)·χ²` and `sin(t·χ) = χ·sin t` pointwise. The `IsChiEntry` moment
fields therefore determine the characteristic function of a χ entry exactly:

  `E[cos(t·χ)] = 1 − (1 − cos t)·E[χ²] = ½ + ½·cos t = cos²(t/2)`,  `E[sin(t·χ)] = 0`.

**Nonnegativity** (`E[cos(t·χ)] = cos²(t/2) ≥ 0`) is the structural property that makes the
Fourier small-ball route (`Talon.Analytic.CombReduction`) uniform over the adversary's shift: at
every frequency the characteristic function of a χ-weighted sum is a *nonnegative product* of
these factors, so all phases can be discarded wholesale against a nonnegative-spectrum majorant.
This file is the probabilistic entry point of the CLT-free per-row anti-concentration bound; it
consumes only the `IsChiEntry` structure fields (no independence — the product formula over a row
is layered on separately).
-/

open MeasureTheory

namespace Talon

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- A χ entry has an integrable square: `χ² ∈ {0,1}` a.e., so it is dominated by `1`. -/
theorem IsChiEntry.integrable_sq [IsFiniteMeasure μ] (h : IsChiEntry X μ) :
    Integrable (fun ω => X ω ^ 2) μ := by
  refine Integrable.mono' (integrable_const 1)
    (h.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [h.mem] with ω hω
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
  rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num

/-- `E[cos(t·χ)] = ½ + ½·cos t`: on the support, `cos(t·χ) = 1 − (1 − cos t)·χ²`, so the
characteristic function is determined by the second moment. -/
theorem IsChiEntry.integral_cos [IsProbabilityMeasure μ] (h : IsChiEntry X μ) (t : ℝ) :
    ∫ ω, Real.cos (t * X ω) ∂μ = 1 / 2 + Real.cos t / 2 := by
  have hae : ∀ᵐ ω ∂μ, Real.cos (t * X ω) = 1 - (1 - Real.cos t) * X ω ^ 2 := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1]
    · rw [mul_neg_one, Real.cos_neg]; ring
    · rw [mul_zero, Real.cos_zero]; ring
    · rw [mul_one]; ring
  rw [integral_congr_ae hae,
    integral_sub (integrable_const 1) (h.integrable_sq.const_mul _),
    integral_const_mul, h.snd_moment, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]
  ring

/-- **The χ characteristic function is a square**: `E[cos(t·χ)] = cos²(t/2)`. Nonnegativity at
every frequency is what lets the Fourier majorant route discard the adversary's shift. -/
theorem IsChiEntry.integral_cos_eq_sq [IsProbabilityMeasure μ] (h : IsChiEntry X μ) (t : ℝ) :
    ∫ ω, Real.cos (t * X ω) ∂μ = Real.cos (t / 2) ^ 2 := by
  have h2 : 2 * (t / 2) = t := by ring
  rw [h.integral_cos, Real.cos_sq, h2]

/-- Nonnegativity of the χ characteristic function. -/
theorem IsChiEntry.integral_cos_nonneg [IsProbabilityMeasure μ] (h : IsChiEntry X μ) (t : ℝ) :
    0 ≤ ∫ ω, Real.cos (t * X ω) ∂μ := by
  rw [h.integral_cos_eq_sq]
  positivity

/-- `E[sin(t·χ)] = 0`: χ is symmetric, so its characteristic function is real. On the support,
`sin(t·χ) = χ·sin t`, so this is the mean-zero field. -/
theorem IsChiEntry.integral_sin (h : IsChiEntry X μ) (t : ℝ) :
    ∫ ω, Real.sin (t * X ω) ∂μ = 0 := by
  have hae : ∀ᵐ ω ∂μ, Real.sin (t * X ω) = X ω * Real.sin t := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1]
    · rw [mul_neg_one, Real.sin_neg]; ring
    · rw [mul_zero, Real.sin_zero]; ring
    · rw [mul_one]; ring
  rw [integral_congr_ae hae, integral_mul_const, h.mean_zero, zero_mul]

end Talon
