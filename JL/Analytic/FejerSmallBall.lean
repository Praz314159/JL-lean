/-
Copyright (c) 2026. Released under Apache 2.0 license.
JL-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Integration
import JL.Defs

/-!
# Fejér-kernel small-ball bounds on `ℤ/qℤ` (CLT-free, Berry–Esseen-free)

This file develops the elementary Fourier-analytic small-ball machinery on `ℤ/qℤ` used by both:
* the dense ternary modular JL route (replacing `BerryEsseenHyp` + `GaussianSmallBallHyp` in Case 3
  and supporting the Orthus dual-group method in `JL.Analytic.CombReduction`), and
* the Kane–Nelson block-sparse JL route (`JL.KaneNelson`, Case 3 via the block row-sum).

Everything here is proved with **0 `sorry` and 0 analytic axioms**:
* `fejerKernel L θ`: nonnegative real trigonometric polynomial
  `L⁻¹ · ((∑_{t < L} cos(t·θ))² + (∑_{t < L} sin(t·θ))²)`.
* `fejerKernel_eq_cos_sum`: Fourier expansion `1 + (2/L) · ∑_{u=1}^{L-1} (L - u) · cos(u·θ)`.
* `fejerKernel_ge_of_centeredMod_le`: `|centeredMod q x| ≤ c` implies
  `fejerKernel L (2π x / q) ≥ L · cos²(2π L c / q)` (no division by zero or `sinc` needed).
* `measureReal_centeredMod_le_of_fejer`: Markov bound on `Pr[|centeredMod q S| ≤ c]` directly from
  `∫ fejerKernel L (2π S / q) dμ`.
* `cos_le_exp_neg_sq_div_two`: `cos θ ≤ exp(-θ²/2)` for `|θ| ≤ π/2`.
* `integral_cos_sin_sum_of_iIndepFun`: for independent symmetric random variables,
  `E[cos(∑ Xⱼ)] = ∏ E[cos(Xⱼ)]` and `E[sin(∑ Xⱼ)] = 0`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace JL.Analytic

/-! ### 1. The discrete Fejér kernel (pure real definition) -/

/-- The discrete Fejér kernel of order `L` evaluated at angle `θ : ℝ`:
`F_L(θ) = L⁻¹ · ((∑_{t < L} cos(t·θ))² + (∑_{t < L} sin(t·θ))²)`.
Using the real sum of squares directly avoids complex-number coercions while preserving
nonnegativity, `2π`-periodicity, and the exact Fourier cosine expansion. -/
noncomputable def fejerKernel (L : ℕ) (θ : ℝ) : ℝ :=
  ((∑ t ∈ range L, Real.cos ((t : ℝ) * θ)) ^ 2 +
    (∑ t ∈ range L, Real.sin ((t : ℝ) * θ)) ^ 2) / (L : ℝ)

/-- Nonnegativity of the Fejér kernel. -/
theorem fejerKernel_nonneg (L : ℕ) (θ : ℝ) : 0 ≤ fejerKernel L θ := by
  unfold fejerKernel
  positivity

/-- Upper bound `fejerKernel L θ ≤ L` (useful for integrability). -/
theorem fejerKernel_le (L : ℕ) (hL : 0 < L) (θ : ℝ) : fejerKernel L θ ≤ 2 * (L : ℝ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hcos : |∑ t ∈ range L, Real.cos ((t : ℝ) * θ)| ≤ (L : ℝ) := by
    calc |∑ t ∈ range L, Real.cos ((t : ℝ) * θ)|
        ≤ ∑ t ∈ range L, |Real.cos ((t : ℝ) * θ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range L, (1 : ℝ) := sum_le_sum fun t _ => Real.abs_cos_le_one _
      _ = (L : ℝ) := by simp
  have hsin : |∑ t ∈ range L, Real.sin ((t : ℝ) * θ)| ≤ (L : ℝ) := by
    calc |∑ t ∈ range L, Real.sin ((t : ℝ) * θ)|
        ≤ ∑ t ∈ range L, |Real.sin ((t : ℝ) * θ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _t ∈ range L, (1 : ℝ) := sum_le_sum fun t _ => Real.abs_sin_le_one _
      _ = (L : ℝ) := by simp
  have hcos2 : (∑ t ∈ range L, Real.cos ((t : ℝ) * θ)) ^ 2 ≤ (L : ℝ) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∑ t ∈ range L, Real.cos ((t : ℝ) * θ))]) hcos
  have hsin2 : (∑ t ∈ range L, Real.sin ((t : ℝ) * θ)) ^ 2 ≤ (L : ℝ) ^ 2 := by
    rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (∑ t ∈ range L, Real.sin ((t : ℝ) * θ))]) hsin
  unfold fejerKernel
  rw [div_le_iff₀ hLpos]
  nlinarith

/-- Double-sum cosine expansion:
`(∑_{t < L} cos(tθ))² + (∑_{t < L} sin(tθ))² = ∑_{s < L} ∑_{t < L} cos((s - t)θ)`. -/
theorem fejer_sq_sum_eq_double_cos (L : ℕ) (θ : ℝ) :
    (∑ t ∈ range L, Real.cos ((t : ℝ) * θ)) ^ 2 +
      (∑ t ∈ range L, Real.sin ((t : ℝ) * θ)) ^ 2 =
    ∑ s ∈ range L, ∑ t ∈ range L, Real.cos (((s : ℝ) - (t : ℝ)) * θ) := by
  rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sub_mul, Real.cos_sub]

/-- Exact Fourier expansion of the Fejér kernel:
`fejerKernel L θ = 1 + (2 / L) · ∑_{u ∈ Ico 1 L} (L - u) · cos(u·θ)` for `0 < L`. -/
theorem fejerKernel_eq_cos_sum {L : ℕ} (hL : 0 < L) (θ : ℝ) :
    fejerKernel L θ =
      1 + (2 / (L : ℝ)) * ∑ u ∈ Ico 1 L, ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hLne : (L : ℝ) ≠ 0 := hLpos.ne'
  -- Prove the numerator identity by induction on `L`!
  have hnum : ∀ n : ℕ,
      ∑ s ∈ range n, ∑ t ∈ range n, Real.cos (((s : ℝ) - (t : ℝ)) * θ) =
        (n : ℝ) + 2 * ∑ u ∈ Ico 1 n, ((n - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      -- Split outer sum at `s = k` and inner sum at `t = k`.
      rw [sum_range_succ]
      have hsplit : ∑ s ∈ range k, ∑ t ∈ range (k + 1), Real.cos (((s : ℝ) - (t : ℝ)) * θ) =
          (∑ s ∈ range k, ∑ t ∈ range k, Real.cos (((s : ℝ) - (t : ℝ)) * θ)) +
            ∑ s ∈ range k, Real.cos (((s : ℝ) - (k : ℝ)) * θ) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun s _ => sum_range_succ _ _
      rw [hsplit, sum_range_succ, ih]
      have hdiag : Real.cos (((k : ℝ) - (k : ℝ)) * θ) = 1 := by
        rw [sub_self, zero_mul, Real.cos_zero]
      have hsymm : ∑ s ∈ range k, Real.cos (((s : ℝ) - (k : ℝ)) * θ) =
          ∑ t ∈ range k, Real.cos (((k : ℝ) - (t : ℝ)) * θ) := by
        refine sum_congr rfl fun s _ => ?_
        rw [show ((s : ℝ) - (k : ℝ)) * θ = -(((k : ℝ) - (s : ℝ)) * θ) by ring, Real.cos_neg]
      -- Reindex `t ∈ range k` by `u = k - t ∈ Ico 1 (k + 1)`.
      have hreindex : ∑ t ∈ range k, Real.cos (((k : ℝ) - (t : ℝ)) * θ) =
          ∑ u ∈ Ico 1 (k + 1), Real.cos ((u : ℝ) * θ) := by
        refine sum_bij (fun t _ => k - t) ?_ ?_ ?_ ?_
        · intro t ht
          simp only [mem_range] at ht
          simp only [mem_Ico]
          omega
        · intro t₁ ht₁ t₂ ht₂ h
          simp only [mem_range] at ht₁ ht₂
          omega
        · intro u hu
          simp only [mem_Ico] at hu
          refine ⟨k - u, mem_range.mpr (by omega), by omega⟩
        · intro t ht
          simp only [mem_range] at ht
          have hcast : ((k - t : ℕ) : ℝ) = (k : ℝ) - (t : ℝ) := Nat.cast_sub ht.le
          rw [hcast]
      -- Now match the `Ico 1 (k + 1)` sum on the RHS.
      have hrhs : ∑ u ∈ Ico 1 (k + 1), ((k + 1 - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ) =
          (∑ u ∈ Ico 1 k, ((k - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ)) +
            ∑ u ∈ Ico 1 (k + 1), Real.cos ((u : ℝ) * θ) := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [zero_add, Ico_self, sum_empty, add_zero,
            Ico_eq_empty (by norm_num : ¬(1 < 0))]
        · have h1le : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
          rw [sum_Ico_succ_top h1le, sum_Ico_succ_top h1le]
          simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul]
          have hterm : ∑ u ∈ Ico 1 k, ((k + 1 - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ) =
              (∑ u ∈ Ico 1 k, ((k - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * θ)) +
                ∑ u ∈ Ico 1 k, Real.cos ((u : ℝ) * θ) := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun u hu => ?_
            simp only [mem_Ico] at hu
            have hsub : k + 1 - u = (k - u) + 1 := by omega
            rw [hsub, Nat.cast_add, Nat.cast_one]
            ring
          linarith [hterm]
      rw [hdiag, hsymm, hreindex, hrhs, Nat.cast_succ]
      ring
  unfold fejerKernel
  rw [fejer_sq_sum_eq_double_cos, hnum L, add_div, div_self hLne]
  ring

/-- `2π`-periodicity on integers: reducing `x` modulo `q` does not change
`fejerKernel L (2π · x / q)`. -/
theorem fejerKernel_centeredMod (L q : ℕ) (hq : 0 < q) (x : ℤ) :
    fejerKernel L (2 * Real.pi * (x : ℝ) / (q : ℝ)) =
      fejerKernel L (2 * Real.pi * (centeredMod q x : ℝ) / (q : ℝ)) := by
  have hqne : (q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  have hz : x = centeredMod q x + (q : ℤ) * Int.bdiv x q := by
    simp only [centeredMod]
    rw [Int.bmod_eq_self_sub_mul_bdiv]; ring
  have hangle : ∀ t : ℕ,
      (t : ℝ) * (2 * Real.pi * (x : ℝ) / (q : ℝ)) =
        (t : ℝ) * (2 * Real.pi * (centeredMod q x : ℝ) / (q : ℝ)) +
          (((t : ℤ) * Int.bdiv x q : ℤ) : ℝ) * (2 * Real.pi) := by
    intro t
    have hx : (x : ℝ) = (centeredMod q x : ℝ) + (q : ℝ) * (Int.bdiv x q : ℝ) := by
      exact_mod_cast hz
    rw [hx]
    push_cast
    field_simp [hqne]
  unfold fejerKernel
  have hcos : ∑ t ∈ range L, Real.cos ((t : ℝ) * (2 * Real.pi * (x : ℝ) / (q : ℝ))) =
      ∑ t ∈ range L, Real.cos ((t : ℝ) * (2 * Real.pi * (centeredMod q x : ℝ) / (q : ℝ))) :=
    sum_congr rfl fun t _ => by rw [hangle t, Real.cos_add_int_mul_two_pi]
  have hsin : ∑ t ∈ range L, Real.sin ((t : ℝ) * (2 * Real.pi * (x : ℝ) / (q : ℝ))) =
      ∑ t ∈ range L, Real.sin ((t : ℝ) * (2 * Real.pi * (centeredMod q x : ℝ) / (q : ℝ))) :=
    sum_congr rfl fun t _ => by rw [hangle t, Real.sin_add_int_mul_two_pi]
  rw [hcos, hsin]

/-- Lower bound on the Fejér kernel near `0`: if `|θ| ≤ δ` and `L · δ ≤ π / 2`, then
`fejerKernel L θ ≥ L · cos²(L · δ)`. Avoids any `0/0` Dirichlet-quotient singularity. -/
theorem fejerKernel_ge_of_abs_le {L : ℕ} (hL : 0 < L) {θ δ : ℝ}
    (hθ : |θ| ≤ δ) (hδL : (L : ℝ) * δ ≤ Real.pi / 2) :
    (L : ℝ) * Real.cos ((L : ℝ) * δ) ^ 2 ≤ fejerKernel L θ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδ0 : 0 ≤ δ := (abs_nonneg θ).trans hθ
  have hcos_nonneg : 0 ≤ Real.cos ((L : ℝ) * δ) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hLpos.le hδ0, Real.pi_pos], hδL⟩
  have hsum_ge : (L : ℝ) * Real.cos ((L : ℝ) * δ) ≤ ∑ t ∈ range L, Real.cos ((t : ℝ) * θ) := by
    calc (L : ℝ) * Real.cos ((L : ℝ) * δ)
        = ∑ _t ∈ range L, Real.cos ((L : ℝ) * δ) := by simp
      _ ≤ ∑ t ∈ range L, Real.cos ((t : ℝ) * θ) := by
          refine sum_le_sum fun t ht => ?_
          have htL : (t : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (mem_range.mp ht).le
          have habs : |(t : ℝ) * θ| ≤ (L : ℝ) * δ := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg t)]
            exact mul_le_mul htL hθ (abs_nonneg θ) hLpos.le
          rw [← Real.cos_abs ((t : ℝ) * θ)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (hδL.trans (by linarith [Real.pi_pos])) habs
  have hsq : ((L : ℝ) * Real.cos ((L : ℝ) * δ)) ^ 2 ≤
      (∑ t ∈ range L, Real.cos ((t : ℝ) * θ)) ^ 2 := by
    nlinarith [mul_nonneg hLpos.le hcos_nonneg, hsum_ge]
  unfold fejerKernel
  rw [le_div_iff₀ hLpos]
  nlinarith [sq_nonneg (∑ t ∈ range L, Real.sin ((t : ℝ) * θ))]

/-- Specialization of `fejerKernel_ge_of_abs_le` to modular residues `|centeredMod q x| ≤ c`. -/
theorem fejerKernel_ge_of_centeredMod_le {L q : ℕ} (hL : 0 < L) (hq : 0 < q) {x : ℤ} {c : ℝ}
    (hx : |(centeredMod q x : ℝ)| ≤ c)
    (hsmall : 2 * Real.pi * (L : ℝ) * c / (q : ℝ) ≤ Real.pi / 2) :
    (L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2 ≤
      fejerKernel L (2 * Real.pi * (x : ℝ) / (q : ℝ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [fejerKernel_centeredMod L q hq x]
  have hθ : |2 * Real.pi * (centeredMod q x : ℝ) / (q : ℝ)| ≤ 2 * Real.pi * c / (q : ℝ) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      abs_of_nonneg hqpos.le]
    gcongr
  have hmul : (L : ℝ) * (2 * Real.pi * c / (q : ℝ)) = 2 * Real.pi * (L : ℝ) * c / (q : ℝ) := by
    ring
  rw [← hmul] at hsmall ⊢
  exact fejerKernel_ge_of_abs_le hL hθ hsmall

/-! ### 2. Markov small-ball inequality via the Fejér kernel -/

/-- **Fejér-kernel Markov small-ball bound on `ℤ/qℤ`.** For any measurable integer random variable
`S : Ω → ℤ`, `0 < L`, `0 < q`, and `2π L c / q < π / 2`,
`Pr[|centeredMod q S| ≤ c] ≤ (∫ fejerKernel L (2π S / q) dμ) / (L · cos²(2π L c / q))`. -/
theorem measureReal_centeredMod_le_of_fejer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → ℤ} (hS : AEMeasurable S μ) {L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    {c : ℝ} (hsmall : 2 * Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} ≤
      (∫ ω, fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ) /
        ((L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hc : c < 0
  · have hempty : {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (abs_nonneg _)
    rw [hempty, measureReal_empty]
    exact div_nonneg (integral_nonneg fun ω => fejerKernel_nonneg L _) (by positivity)
  push Not at hc
  have harg0 : 0 ≤ 2 * Real.pi * (L : ℝ) * c / (q : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsmall⟩
  set M : ℝ := (L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2
  have hMpos : 0 < M := by positivity
  set f : Ω → ℝ := fun ω => fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))
  have hf_meas : AEMeasurable f μ :=
    (measurable_from_top (f := fun z : ℤ => fejerKernel L (2 * Real.pi * (z : ℝ) / (q : ℝ)))).comp_aemeasurable hS
  have hf_int : Integrable f μ := by
    refine Integrable.mono' (integrable_const (2 * (L : ℝ))) hf_meas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (fejerKernel_nonneg L _)]
    exact fejerKernel_le L hL _
  have hsub : {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} ⊆ {ω | M ≤ f ω} := fun ω hω =>
    fejerKernel_ge_of_centeredMod_le hL hq hω hsmall.le
  have hmarkov : M * μ.real {ω | M ≤ f ω} ≤ ∫ ω, f ω ∂μ :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω => fejerKernel_nonneg L _)
      hf_int M
  rw [le_div_iff₀' hMpos]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hMpos.le).trans hmarkov

/-! ### 3. Elementary Gaussian cosine bound: `cos θ ≤ exp(-θ²/2)` on `[-π/2, π/2]` -/

/-- For all `|θ| ≤ π / 2`, `cos θ ≤ exp(-θ² / 2)`.
Proved cleanly without logarithms or Taylor series via `f(x) = cos x · exp(x²/2)` on `[0, π/2]`:
`g(x) = sin x - x cos x` satisfies `g(0) = 0` and `g'(x) = x sin x ≥ 0`, so `f'(x) = -g(x) exp(x²/2) ≤ 0`. -/
theorem cos_le_exp_neg_sq_div_two {θ : ℝ} (hθ : |θ| ≤ Real.pi / 2) :
    Real.cos θ ≤ Real.exp (-(θ ^ 2 / 2)) := by
  -- Reduce to `x = |θ| ∈ [0, π/2]` by evenness.
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) by
    have h := hnonneg |θ| (abs_nonneg θ) hθ
    rwa [Real.cos_abs, sq_abs] at h
  intro x hx0 hxpi
  -- Step 1: `g(t) = sin t - t * cos t ≥ 0` on `[0, π/2]` since `g'(t) = t * sin t ≥ 0`.
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ Real.sin t - t * Real.cos t := by
    intro t ht
    have hmono : MonotoneOn (fun u : ℝ => Real.sin u - u * Real.cos u) (Set.Icc 0 (Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
      · exact (Real.differentiable_sin.sub
          (differentiable_id.mul Real.differentiable_cos)).differentiableOn
      · intro u hu
        have hdu : HasDerivAt (fun z : ℝ => Real.sin z - z * Real.cos z) (u * Real.sin u) u := by
          have h1 := Real.hasDerivAt_sin u
          have h2 := (hasDerivAt_id u).mul (Real.hasDerivAt_cos u)
          exact (h1.sub h2).congr_deriv (by simp only [id_eq]; ring)
        rw [hdu.deriv]
        have hu' : u ∈ Set.Icc 0 Real.pi := by
          rw [interior_Icc] at hu
          exact ⟨hu.1.le, hu.2.le.trans (by linarith [Real.pi_pos])⟩
        exact mul_nonneg hu'.1 (Real.sin_nonneg_of_mem_Icc hu')
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have := hmono h0 ht ht.1
    simpa using this
  -- Step 2: `f(t) = cos t * exp(t²/2)` is antitone on `[0, π/2]`.
  have hf_anti : AntitoneOn (fun u : ℝ => Real.cos u * Real.exp (u ^ 2 / 2))
      (Set.Icc 0 (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · exact (Real.continuous_cos.mul
        (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
    · exact (Real.differentiable_cos.mul
        (Real.differentiable_exp.comp ((differentiable_pow 2).div_const 2))).differentiableOn
    · intro u hu
      have hdu : HasDerivAt (fun z : ℝ => Real.cos z * Real.exp (z ^ 2 / 2))
          (-(Real.sin u - u * Real.cos u) * Real.exp (u ^ 2 / 2)) u := by
        have h1 := Real.hasDerivAt_cos u
        have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) u u :=
          ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by norm_num)
        have h2 : HasDerivAt (fun z : ℝ => Real.exp (z ^ 2 / 2)) (Real.exp (u ^ 2 / 2) * u) u :=
          hsq.exp
        exact (h1.mul h2).congr_deriv (by ring)
      rw [hdu.deriv]
      have huIcc : u ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := interior_subset hu
      nlinarith [hg u huIcc, Real.exp_pos (u ^ 2 / 2)]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hfx := hf_anti h0 ⟨hx0, hxpi⟩ hx0
  simp only [Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at hfx
  -- Multiply `cos x * exp(x²/2) ≤ 1` by `exp(-(x²/2)) > 0`.
  have hexp : 0 < Real.exp (-(x ^ 2 / 2)) := Real.exp_pos _
  calc Real.cos x
      = (Real.cos x * Real.exp (x ^ 2 / 2)) * Real.exp (-(x ^ 2 / 2)) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ ≤ 1 * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_right hfx hexp.le
    _ = Real.exp (-(x ^ 2 / 2)) := one_mul _

/-! ### 4. Characteristic-function product formula for independent symmetric sums -/

/-- Simultaneous product identity for `cos` and `sin` of a sum of independent symmetric real random
variables: if `X` is an `iIndepFun` family of a.e.-measurable real random variables with
`∫ sin(Xⱼ) dμ = 0`, then `∫ cos(∑_{j ∈ s} Xⱼ) dμ = ∏_{j ∈ s} ∫ cos(Xⱼ) dμ` and
`∫ sin(∑_{j ∈ s} Xⱼ) dμ = 0`. -/
theorem integral_cos_sin_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hIndep : iIndepFun X μ) (hMeas : ∀ j, Measurable (X j))
    (hSin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0) (s : Finset ι) :
    (∫ ω, Real.cos (∑ j ∈ s, X j ω) ∂μ = ∏ j ∈ s, ∫ ω, Real.cos (X j ω) ∂μ) ∧
      (∫ ω, Real.sin (∑ j ∈ s, X j ω) ∂μ = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integral_const]
  | @insert a t ha ih =>
    have hsum_eq : (∑ j ∈ t, X j) = fun ω => ∑ j ∈ t, X j ω := by
      funext ω; simp only [Finset.sum_apply]
    have hInd_at : IndepFun (X a) (fun ω => ∑ j ∈ t, X j ω) μ := by
      rw [← hsum_eq]
      exact (hIndep.indepFun_finsetSum_of_notMem hMeas ha).symm
    have hSmeas : AEMeasurable (fun ω => ∑ j ∈ t, X j ω) μ := by
      rw [← hsum_eq]
      exact (Finset.aemeasurable_sum t fun j _ => (hMeas j).aemeasurable)
    have hca : AEMeasurable (fun ω => Real.cos (X a ω)) μ :=
      Real.continuous_cos.measurable.comp_aemeasurable (hMeas a).aemeasurable
    have hsa : AEMeasurable (fun ω => Real.sin (X a ω)) μ :=
      Real.continuous_sin.measurable.comp_aemeasurable (hMeas a).aemeasurable
    have hct : AEMeasurable (fun ω => Real.cos (∑ j ∈ t, X j ω)) μ :=
      Real.continuous_cos.measurable.comp_aemeasurable hSmeas
    have hst : AEMeasurable (fun ω => Real.sin (∑ j ∈ t, X j ω)) μ :=
      Real.continuous_sin.measurable.comp_aemeasurable hSmeas
    have hcc : IndepFun (fun ω => Real.cos (X a ω)) (fun ω => Real.cos (∑ j ∈ t, X j ω)) μ :=
      hInd_at.comp Real.continuous_cos.measurable Real.continuous_cos.measurable
    have hss : IndepFun (fun ω => Real.sin (X a ω)) (fun ω => Real.sin (∑ j ∈ t, X j ω)) μ :=
      hInd_at.comp Real.continuous_sin.measurable Real.continuous_sin.measurable
    have hsc : IndepFun (fun ω => Real.sin (X a ω)) (fun ω => Real.cos (∑ j ∈ t, X j ω)) μ :=
      hInd_at.comp Real.continuous_sin.measurable Real.continuous_cos.measurable
    have hcs : IndepFun (fun ω => Real.cos (X a ω)) (fun ω => Real.sin (∑ j ∈ t, X j ω)) μ :=
      hInd_at.comp Real.continuous_cos.measurable Real.continuous_sin.measurable
    have hProdInt : ∀ f g : Ω → ℝ, AEMeasurable f μ → AEMeasurable g μ →
        (∀ ω, |f ω| ≤ 1) → (∀ ω, |g ω| ≤ 1) → Integrable (fun ω => f ω * g ω) μ := by
      intro f g hf hg hfb hgb
      refine Integrable.mono' (integrable_const 1)
        (hf.mul hg).aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (hfb ω) (abs_nonneg _) (hgb ω)
    constructor
    · -- Cosine step
      have hrew : (fun ω => Real.cos (∑ j ∈ insert a t, X j ω)) =
          fun ω => Real.cos (X a ω) * Real.cos (∑ j ∈ t, X j ω) -
            Real.sin (X a ω) * Real.sin (∑ j ∈ t, X j ω) := by
        funext ω
        rw [Finset.sum_insert ha, Real.cos_add]
      rw [hrew, integral_sub
        (hProdInt _ _ hca hct (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_cos_le_one _))
        (hProdInt _ _ hsa hst (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_sin_le_one _))]
      rw [hcc.integral_fun_mul_eq_mul_integral hca.aestronglyMeasurable hct.aestronglyMeasurable,
          hss.integral_fun_mul_eq_mul_integral hsa.aestronglyMeasurable hst.aestronglyMeasurable,
          ih.1, hSin a, zero_mul, sub_zero, Finset.prod_insert ha]
    · -- Sine step
      have hrew : (fun ω => Real.sin (∑ j ∈ insert a t, X j ω)) =
          fun ω => Real.sin (X a ω) * Real.cos (∑ j ∈ t, X j ω) +
            Real.cos (X a ω) * Real.sin (∑ j ∈ t, X j ω) := by
        funext ω
        rw [Finset.sum_insert ha, Real.sin_add]
      rw [hrew, integral_add
        (hProdInt _ _ hsa hct (fun _ => Real.abs_sin_le_one _) (fun _ => Real.abs_cos_le_one _))
        (hProdInt _ _ hca hst (fun _ => Real.abs_cos_le_one _) (fun _ => Real.abs_sin_le_one _))]
      rw [hsc.integral_fun_mul_eq_mul_integral hsa.aestronglyMeasurable hct.aestronglyMeasurable,
          hcs.integral_fun_mul_eq_mul_integral hca.aestronglyMeasurable hst.aestronglyMeasurable,
          hSin a, ih.2, zero_mul, mul_zero, add_zero]

end JL.Analytic
