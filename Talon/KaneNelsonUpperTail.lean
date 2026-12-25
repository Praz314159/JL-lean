/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Real
import Talon.KaneNelsonCase1

/-!
# Kane–Nelson block-sparse JL — universal ℓ₂ completeness upper tail (0 axioms)

This module proves a **100% universal, zero-axiom, non-asymptotic 128-bit ℓ₂ completeness upper
tail** for the `n = 1024 = 32 × 32` Kane–Nelson block-sparse JL matrix, valid for **every** vector
`w : Fin m → ℤ` and **every** dimension `m` (with no Gaussian heuristic and no density assumption
on `w`).

## Proof architecture (Hubbard–Stratonovich + Weighted AM–GM + Light/Heavy Split)

For a single Kane–Nelson block `J⁽ᵇ⁾` of `B = 32` rows and any unit vector `u` (`∑ u_j² = 1`):

1. **Exact Hubbard–Stratonovich identity (`IsKNBlock.lintegral_exp_energy_eq_gauss`):**
   Using `e^{θ ‖z‖₂²} = E_{g ~ N(0, I_B)}[e^{√(2θ) ⟨g, z⟩}]` and Tonelli (`lintegral_lintegral_swap`),
   `E[e^{θ Y_b(u)}] = E_{g ~ N(0, I_B)}[ ∏_j ((1/B) ∑_r cosh(√(2θ) u_j g_r)) ]`.
2. **Weighted AM–GM reduction to equal-weight vectors (`knBlock_mgf_le_sup_equal_weight`):**
   With `t_j = u_j²` (`∑ t_j = 1`), pointwise weighted AM–GM (`Real.geom_mean_le_arith_mean_weighted`)
   eliminates the ambient dimension `m` completely:
   `E[e^{θ Y_b(u)}] ≤ sup_{t ∈ (0, 1]} E_{g ~ N(0, I_B)}[ ((1/B) ∑_r cosh(√(2θt) g_r))^{1/t} ]`.
3. **Light regime (`0 < t ≤ 1/9`, at `θ = 2, B = 32`):**
   Using `1 + ∑ a_r ≤ ∏ (1 + a_r)`, `1 + (cosh x - 1)/32 ≤ exp(x²/36)` for `|x| ≤ 8/3`, and
   `1 + (cosh x - 1)/32 ≤ exp(x²/16)` for all `x ∈ ℝ`, the `B`-dimensional integral factors into
   `B = 32` identical 1D Gaussian integrals bounded via a 2-piece shift bound (`|g| ≤ 4` and `|g| > 4`):
   `≤ (3/√7 + √2 e⁻⁴)³² ≤ (29/25)³²`.
4. **Heavy regime (`1/9 < t ≤ 1`, at `θ = 2, B = 32`):**
   Writing `k = ⌊1/t⌋ ∈ {1, …, 8}` and `λ = 1/t - k ∈ [0, 1)`, rescaled 2-term AM–GM reduces to
   integer moments `E[F_t(g)^m]` (`m ∈ {k, k+1}`), which expand as finite averages over
   `(Fin m → Fin B) × (Fin m → Bool)`. A 4-line martingale induction on `m` proves
   `e^{-mα} M_m(α) ≤ ∏_{j < m} (1 + (cosh(2αj) - 1)/B)`, yielding `≤ 69 ≤ (29/25)³²`.
5. **Chernoff over `s = 32` independent blocks (`knMatrix_upper_tail_1024_129`, `knMatrix_two_sided_1024`):**
   * `Pr[‖Jw‖₂ ≥ 11 · ‖w‖₂] ≤ exp(-242) · (29/25)¹⁰²⁴ ≤ 2⁻¹²⁹` (for every `w ≠ 0`).
   * Combined with `case1_lower_tail_32x32` (`Pr[‖Jw‖₂ ≤ √5 · ‖w‖₂] ≤ 2⁻¹²⁹`), we obtain the full
     **0-axiom two-sided 128-bit Kane–Nelson JL theorem**:
     `Pr[‖Jw‖₂ ≤ √5 · ‖w‖₂ ∨ 11 · ‖w‖₂ ≤ ‖Jw‖₂] ≤ 2⁻¹²⁸`,
     together with the bundled completeness + mod-`q` soundness theorem
     `knMatrix_complete_and_sound_1024`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Talon.KaneNelson

/-! ### 1. Elementary scalar & finite-product inequalities -/

/-- For any nonnegative family `a : ι → ℝ`, `1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i)`. -/
theorem one_add_sum_le_prod_one_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have iht := ih hat
    have hsum_nn : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg hat
    nlinarith

/-- Elementary bound `1 ≤ cosh x` for all `x ∈ ℝ`. -/
theorem one_le_cosh_real (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq, Real.exp_neg]
  have hpos : 0 < Real.exp x := Real.exp_pos x
  have hsq : 0 ≤ (Real.exp x - 1) ^ 2 := sq_nonneg _
  have hmul : 2 * Real.exp x ≤ Real.exp x * Real.exp x + 1 := by nlinarith
  have hdiv : 2 ≤ Real.exp x + (Real.exp x)⁻¹ := by
    have h1 := (le_div_iff₀ hpos).mpr hmul
    have h2 : (Real.exp x * Real.exp x + 1) / Real.exp x = Real.exp x + (Real.exp x)⁻¹ := by
      field_simp [hpos.ne']
    linarith
  linarith

/-- Elementary sign of `sinh x` for `x ≥ 0`. -/
theorem sinh_nonneg_of_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ Real.exp x := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- For all `x ≥ 0`, `x * sinh x ≥ 2 * (cosh x - 1)`, so `x ↦ (cosh x - 1) / x²` is monotone on
`(0, ∞)`. -/
theorem two_mul_cosh_sub_one_le_mul_sinh {x : ℝ} (hx : 0 ≤ x) :
    2 * (Real.cosh x - 1) ≤ x * Real.sinh x := by
  have hh' : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * Real.cosh t - Real.sinh t := by
    have hmono : MonotoneOn (fun t : ℝ => t * Real.cosh t - Real.sinh t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · intro t _
        exact (((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub
          (Real.hasDerivAt_sinh t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun s : ℝ => s * Real.cosh s - Real.sinh s) (t * Real.sinh t) t := by
          have h1 : HasDerivAt (fun s : ℝ => s * Real.cosh s)
              (1 * Real.cosh t + t * Real.sinh t) t :=
            (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
          have h2 := h1.sub (Real.hasDerivAt_sinh t)
          have hrew : (1 * Real.cosh t + t * Real.sinh t) - Real.cosh t = t * Real.sinh t := by ring
          rwa [hrew] at h2
        rw [hd.deriv]
        exact mul_nonneg ht.le (sinh_nonneg_of_nonneg ht.le)
    intro t ht
    have h0 := hmono Set.self_mem_Ici ht ht
    simpa using h0
  have hmono : MonotoneOn (fun t : ℝ => t * Real.sinh t - 2 * (Real.cosh t - 1)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((continuous_id.mul Real.continuous_sinh).sub
        (continuous_const.mul (Real.continuous_cosh.sub continuous_const))).continuousOn
    · intro t _
      exact (((hasDerivAt_id t).mul (Real.hasDerivAt_sinh t)).sub
        (((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (fun s : ℝ => s * Real.sinh s - 2 * (Real.cosh s - 1))
          (t * Real.cosh t - Real.sinh t) t := by
        have h1 : HasDerivAt (fun s : ℝ => s * Real.sinh s)
            (1 * Real.sinh t + t * Real.cosh t) t :=
          (hasDerivAt_id t).mul (Real.hasDerivAt_sinh t)
        have h2 : HasDerivAt (fun s : ℝ => 2 * (Real.cosh s - 1)) (2 * Real.sinh t) t := by
          simpa using ((Real.hasDerivAt_cosh t).sub_const 1).const_mul 2
        have h3 := h1.sub h2
        have hrew : (1 * Real.sinh t + t * Real.cosh t) - 2 * Real.sinh t =
            t * Real.cosh t - Real.sinh t := by ring
        rwa [hrew] at h3
      rw [hd.deriv]
      exact hh' t ht.le
  have h0 := hmono Set.self_mem_Ici hx hx
  simp only [zero_mul, Real.cosh_zero, sub_self, mul_zero] at h0
  linarith

/-- `(cosh x - 1) / x²` is monotone on `(0, ∞)`. -/
theorem cosh_sub_one_div_sq_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Real.cosh x - 1) / x ^ 2 ≤ (Real.cosh y - 1) / y ^ 2 := by
  have hmono : MonotoneOn (fun t : ℝ => (Real.cosh t - 1) / t ^ 2) (Set.Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
    · intro t ht
      exact (((Real.continuous_cosh.sub continuous_const).continuousAt.div
        (continuous_pow 2).continuousAt (pow_ne_zero 2 (ne_of_gt ht)))).continuousWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (((Real.hasDerivAt_cosh t).sub_const 1).div
        (hasDerivAt_pow 2 t) (pow_ne_zero 2 (ne_of_gt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht0 : t ≠ 0 := ne_of_gt ht
      have hd : HasDerivAt (fun s : ℝ => (Real.cosh s - 1) / s ^ 2)
          ((Real.sinh t * t ^ 2 - (Real.cosh t - 1) * (2 * t ^ (2 - 1))) / (t ^ 2) ^ 2) t :=
        ((Real.hasDerivAt_cosh t).sub_const 1).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
      rw [hd.deriv]
      have hnum : 0 ≤ Real.sinh t * t ^ 2 - (Real.cosh t - 1) * (2 * t ^ (2 - 1)) := by
        have h1 := two_mul_cosh_sub_one_le_mul_sinh ht.le
        have hrew : Real.sinh t * t ^ 2 - (Real.cosh t - 1) * (2 * t ^ (2 - 1)) =
            t * (t * Real.sinh t - 2 * (Real.cosh t - 1)) := by ring
        rw [hrew]
        exact mul_nonneg ht.le (by linarith)
      exact div_nonneg hnum (sq_nonneg _)
  exact hmono hx (lt_of_lt_of_le hx hxy) hxy

/-- Endpoint quadratic majorization for `cosh x - 1`: if `cosh X - 1 ≤ A * X²` (`0 < X`), then
`cosh x - 1 ≤ A * x²` for all `|x| ≤ X`. -/
theorem cosh_sub_one_le_of_endpoint {X A x : ℝ} (hX : 0 < X) (hA : Real.cosh X - 1 ≤ A * X ^ 2)
    (hx : |x| ≤ X) :
    Real.cosh x - 1 ≤ A * x ^ 2 := by
  have heven : Real.cosh x = Real.cosh |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [heven, ← sq_abs x]
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0]; simp
  · have hm := cosh_sub_one_div_sq_mono hpos hx
    have hX2 : 0 < X ^ 2 := sq_pos_of_pos hX
    have hA' : (Real.cosh X - 1) / X ^ 2 ≤ A := (div_le_iff₀ hX2).mpr hA
    have hle := hm.trans hA'
    exact (div_le_iff₀ (sq_pos_of_pos hpos)).mp hle

/-- Convex linear majorization on `[0, M]`: for `0 < M` and `0 ≤ u ≤ M`,
`cosh u - 1 ≤ (u / M) * (cosh M - 1)`. -/
theorem cosh_sub_one_le_linear {M u : ℝ} (hM : 0 < M) (hu0 : 0 ≤ u) (huM : u ≤ M) :
    Real.cosh u - 1 ≤ (u / M) * (Real.cosh M - 1) := by
  have h1 : Real.cosh u - 1 ≤ ((Real.cosh M - 1) / M ^ 2) * u ^ 2 := by
    refine cosh_sub_one_le_of_endpoint hM ?_ (by rwa [abs_of_nonneg hu0])
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
    rw [div_mul_cancel₀ _ hM2]
  have hcosh_nn : 0 ≤ Real.cosh M - 1 := by linarith [one_le_cosh_real M]
  have hu2 : u ^ 2 / M ^ 2 ≤ u / M := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hM) hM]
    have hprod : 0 ≤ u * (M - u) := mul_nonneg hu0 (by linarith)
    have hprod2 : 0 ≤ M * (u * (M - u)) := mul_nonneg hM.le hprod
    linarith
  calc Real.cosh u - 1
      ≤ ((Real.cosh M - 1) / M ^ 2) * u ^ 2 := h1
    _ = (Real.cosh M - 1) * (u ^ 2 / M ^ 2) := by ring
    _ ≤ (Real.cosh M - 1) * (u / M) := mul_le_mul_of_nonneg_left hu2 hcosh_nn
    _ = (u / M) * (Real.cosh M - 1) := by ring

/-- Concrete upper bound `e < 2.718282`. -/
private theorem exp_one_lt_2718282 : Real.exp 1 < (2.718282 : ℝ) :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- Concrete lower bound `2.718281 < e`. -/
private theorem exp_one_gt_2718281 : (2.718281 : ℝ) < Real.exp 1 :=
  lt_trans (by norm_num) Real.exp_one_gt_d9

/-- Small-`|x|` bound (`|x| ≤ 8/3`): `1 + (cosh x - 1) / 32 ≤ exp(x² / 36)`. -/
theorem one_add_cosh_div32_le_exp_sq_div36 {x : ℝ} (hx : |x| ≤ 8 / 3) :
    1 + (Real.cosh x - 1) / 32 ≤ Real.exp (x ^ 2 / 36) := by
  have hexp83 : Real.exp (8 / 3 : ℝ) ≤ 144 / 10 := by
    have hcube : Real.exp (8 / 3 : ℝ) ^ 3 ≤ (144 / 10 : ℝ) ^ 3 := by
      have he3 : Real.exp (8 / 3 : ℝ) ^ 3 = Real.exp (8 : ℝ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have he8 : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he3, he8]
      have h1 : Real.exp 1 ^ 8 ≤ (2.718282 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 8
      exact h1.trans (by norm_num)
    by_contra hlt
    push Not at hlt
    have hgt : (144 / 10 : ℝ) ^ 3 < Real.exp (8 / 3 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hcosh83 : Real.cosh (8 / 3 : ℝ) - 1 ≤ (8 / 9 : ℝ) * (8 / 3 : ℝ) ^ 2 := by
    rw [Real.cosh_eq]
    have hneg : Real.exp (-(8 / 3 : ℝ)) ≤ 1 / 10 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have hcube : (10 : ℝ) ^ 3 ≤ Real.exp (8 / 3 : ℝ) ^ 3 := by
        have he3 : Real.exp (8 / 3 : ℝ) ^ 3 = Real.exp (8 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have he8 : Real.exp (8 : ℝ) = Real.exp 1 ^ 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he3, he8]
        calc (10 : ℝ) ^ 3 ≤ (2.718281 : ℝ) ^ 8 := by norm_num
          _ ≤ Real.exp 1 ^ 8 := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718281.le 8
      have h10 : (1 / 10 : ℝ)⁻¹ = 10 := by norm_num
      rw [h10]
      by_contra hlt
      push Not at hlt
      have hgt : Real.exp (8 / 3 : ℝ) ^ 3 < (10 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
      linarith
    linarith
  have hquad := cosh_sub_one_le_of_endpoint (X := 8 / 3) (A := 8 / 9) (by norm_num) hcosh83 hx
  have hlin : 1 + (Real.cosh x - 1) / 32 ≤ 1 + x ^ 2 / 36 := by linarith
  exact hlin.trans (by linarith [Real.add_one_le_exp (x ^ 2 / 36)])

/-- Global bound for all `x ∈ ℝ`: `1 + (cosh x - 1) / 32 ≤ exp(x² / 16)`. -/
theorem one_add_cosh_div32_le_exp_sq_div16 (x : ℝ) :
    1 + (Real.cosh x - 1) / 32 ≤ Real.exp (x ^ 2 / 16) := by
  have heven : Real.cosh x = Real.cosh |x| := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.cosh_neg]
  rw [heven, ← sq_abs x]
  set y : ℝ := |x|
  have hy0 : 0 ≤ y := abs_nonneg x
  have hexp4_lt : Real.exp (4 : ℝ) < 55 := by
    have h4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    calc Real.exp 1 ^ 4 ≤ (2.718282 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 4
      _ < 55 := by norm_num
  have hexp5_lt : Real.exp (5 : ℝ) < 149 := by
    have h5 : Real.exp (5 : ℝ) = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc Real.exp 1 ^ 5 ≤ (2.718282 : ℝ) ^ 5 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 5
      _ < 149 := by norm_num
  have hexp5_gt : (148 : ℝ) < Real.exp (5 : ℝ) := by
    have h5 : Real.exp (5 : ℝ) = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h5]
    calc (148 : ℝ) < (2.718281 : ℝ) ^ 5 := by norm_num
      _ ≤ Real.exp 1 ^ 5 := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718281.le 5
  have hexp6_gt : (400 : ℝ) < Real.exp (6 : ℝ) := by
    have h6 : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    calc (400 : ℝ) < (2.718281 : ℝ) ^ 6 := by norm_num
      _ ≤ Real.exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718281.le 6
  have hcosh_le_exp : ∀ t : ℝ, 0 ≤ t → 1 + (Real.cosh t - 1) / 32 ≤ 1 + Real.exp t / 64 := by
    intro t ht
    rw [Real.cosh_eq]
    have hneg : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  by_cases h4 : y ≤ 4
  · have hcosh4 : Real.cosh (4 : ℝ) - 1 ≤ 2 * (4 : ℝ) ^ 2 := by
      rw [Real.cosh_eq]
      have hneg : Real.exp (-(4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      linarith
    have hq := cosh_sub_one_le_of_endpoint (X := 4) (A := 2) (by norm_num) hcosh4
      (by rwa [abs_of_nonneg hy0])
    have hlin : 1 + (Real.cosh y - 1) / 32 ≤ 1 + y ^ 2 / 16 := by linarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (y ^ 2 / 16)])
  push Not at h4
  by_cases h45 : y ≤ 9 / 2
  · have hexp45 : Real.exp (9 / 2 : ℝ) ≤ 91 := by
      have hsq : Real.exp (9 / 2 : ℝ) ^ 2 ≤ (91 : ℝ) ^ 2 := by
        have he2 : Real.exp (9 / 2 : ℝ) ^ 2 = Real.exp (9 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have he9 : Real.exp (9 : ℝ) = Real.exp 1 ^ 9 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he2, he9]
        calc Real.exp 1 ^ 9 ≤ (2.718282 : ℝ) ^ 9 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 9
          _ ≤ (91 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.exp_pos (9 / 2 : ℝ)]
    have hy2 : (1 : ℝ) ≤ y ^ 2 / 16 := by nlinarith
    calc 1 + (Real.cosh y - 1) / 32
        ≤ 1 + Real.exp y / 64 := hcosh_le_exp y hy0
      _ ≤ 1 + Real.exp (9 / 2 : ℝ) / 64 := by gcongr
      _ ≤ 1 + 91 / 64 := by linarith
      _ ≤ 2.718281 := by norm_num
      _ ≤ Real.exp 1 := exp_one_gt_2718281.le
      _ ≤ Real.exp (y ^ 2 / 16) := Real.exp_le_exp.mpr hy2
  push Not at h45
  by_cases h5 : y ≤ 5
  · have hexp8164 : (213 / 64 : ℝ) ≤ Real.exp (81 / 64 : ℝ) := by
      have hpow : (213 / 64 : ℝ) ^ 4 ≤ Real.exp (81 / 64 : ℝ) ^ 4 := by
        have he4 : Real.exp (81 / 64 : ℝ) ^ 4 = Real.exp (81 / 16 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he4]
        calc (213 / 64 : ℝ) ^ 4 ≤ 148 := by norm_num
          _ ≤ Real.exp (5 : ℝ) := hexp5_gt.le
          _ ≤ Real.exp (81 / 16 : ℝ) := Real.exp_le_exp.mpr (by norm_num)
      by_contra hlt
      push Not at hlt
      have hgt : Real.exp (81 / 64 : ℝ) ^ 4 < (213 / 64 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by norm_num)
      linarith
    have hy2 : (81 / 64 : ℝ) ≤ y ^ 2 / 16 := by nlinarith
    calc 1 + (Real.cosh y - 1) / 32
        ≤ 1 + Real.exp y / 64 := hcosh_le_exp y hy0
      _ ≤ 1 + Real.exp (5 : ℝ) / 64 := by gcongr
      _ ≤ 213 / 64 := by linarith
      _ ≤ Real.exp (81 / 64 : ℝ) := hexp8164
      _ ≤ Real.exp (y ^ 2 / 16) := Real.exp_le_exp.mpr hy2
  push Not at h5
  by_cases h6 : y ≤ 6
  · have hexpy : (148 : ℝ) ≤ Real.exp y := hexp5_gt.le.trans (Real.exp_le_exp.mpr h5.le)
    have hcoeff : (53 / 2368 : ℝ) ≤ Real.exp (-(15 / 4 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have hinv : (53 / 2368 : ℝ)⁻¹ = 2368 / 53 := by norm_num
      rw [hinv]
      have hpow : Real.exp (15 / 4 : ℝ) ^ 4 ≤ (2368 / 53 : ℝ) ^ 4 := by
        have he4 : Real.exp (15 / 4 : ℝ) ^ 4 = Real.exp (15 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have he15 : Real.exp (15 : ℝ) = Real.exp 1 ^ 15 := by
          rw [← Real.exp_nat_mul]; norm_num
        rw [he4, he15]
        calc Real.exp 1 ^ 15 ≤ (2.718282 : ℝ) ^ 15 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 15
          _ ≤ (2368 / 53 : ℝ) ^ 4 := by norm_num
      by_contra hlt
      push Not at hlt
      have hgt : (2368 / 53 : ℝ) ^ 4 < Real.exp (15 / 4 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      linarith
    have hquad : y - 15 / 4 ≤ y ^ 2 / 16 := by nlinarith
    calc 1 + (Real.cosh y - 1) / 32
        ≤ 1 + Real.exp y / 64 := hcosh_le_exp y hy0
      _ ≤ Real.exp y / 148 + Real.exp y / 64 := by linarith
      _ = (53 / 2368 : ℝ) * Real.exp y := by ring
      _ ≤ Real.exp (-(15 / 4 : ℝ)) * Real.exp y :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos y).le
      _ = Real.exp (y - 15 / 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (y ^ 2 / 16) := Real.exp_le_exp.mpr hquad
  · push Not at h6
    have hexpy : (400 : ℝ) ≤ Real.exp y := hexp6_gt.le.trans (Real.exp_le_exp.mpr h6.le)
    have hcoeff : (29 / 1600 : ℝ) ≤ Real.exp (-(4 : ℝ)) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      have hinv : (29 / 1600 : ℝ)⁻¹ = 1600 / 29 := by norm_num
      rw [hinv]; linarith
    have hquad : y - 4 ≤ y ^ 2 / 16 := by nlinarith [sq_nonneg (y / 4 - 2)]
    calc 1 + (Real.cosh y - 1) / 32
        ≤ 1 + Real.exp y / 64 := hcosh_le_exp y hy0
      _ ≤ Real.exp y / 400 + Real.exp y / 64 := by linarith
      _ = (29 / 1600 : ℝ) * Real.exp y := by ring
      _ ≤ Real.exp (-(4 : ℝ)) * Real.exp y :=
          mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos y).le
      _ = Real.exp (y - 4) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (y ^ 2 / 16) := Real.exp_le_exp.mpr hquad

/-! ### 2. Standard Gaussian & `B`-dimensional Gaussian integrals -/

/-- Standard 1D normal measure `N(0, 1)`. -/
noncomputable def stdGauss : Measure ℝ := gaussianReal 0 1

/-- Standard `B`-dimensional normal measure `N(0, I_B)` on `Fin B → ℝ`. -/
noncomputable def stdGaussPi (B : ℕ) : Measure (Fin B → ℝ) :=
  Measure.pi (fun _ : Fin B => stdGauss)

instance : IsProbabilityMeasure stdGauss := by
  unfold stdGauss; infer_instance

instance (B : ℕ) : IsProbabilityMeasure (stdGaussPi B) := by
  unfold stdGaussPi; infer_instance

/-- Exponential MGF of `N(0, 1)`: `∫ x, exp(t * x) ∂stdGauss = exp(t² / 2)`. -/
theorem integral_exp_mul_stdGauss (t : ℝ) :
    ∫ x : ℝ, Real.exp (t * x) ∂stdGauss = Real.exp (t ^ 2 / 2) := by
  have h := ProbabilityTheory.mgf_gaussianReal (p := stdGauss) (X := id) (μ := 0) (v := 1)
    (by simp [stdGauss]) t
  simpa [ProbabilityTheory.mgf] using h

/-- Integrability of `x ↦ exp(t * x)` under `stdGauss`. -/
theorem integrable_exp_mul_stdGauss (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) stdGauss := by
  have h := ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
  simpa [stdGauss] using h

/-- Helper: integrability against `stdGauss` from integrability of `gaussianPDFReal 0 1 x * f x`
against `volume`. -/
theorem integrable_stdGauss_iff {f : ℝ → ℝ} :
    Integrable f stdGauss ↔
      Integrable (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x * f x) volume := by
  rw [stdGauss, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  rw [integrable_withDensity_iff_integrable_smul₀'
    (ProbabilityTheory.measurable_gaussianPDF 0 1).aemeasurable
    (Filter.Eventually.of_forall fun x => by
      change ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x) < ⊤
      exact ENNReal.ofReal_lt_top)]
  simp only [ProbabilityTheory.toReal_gaussianPDF, smul_eq_mul]

/-- Quadratic exponential integral under `stdGauss`: for `2 * a < 1`,
`∫ x, exp(a * x²) ∂stdGauss = 1 / √(1 - 2 * a)`. -/
theorem integral_exp_quad_stdGauss {a : ℝ} (ha : 2 * a < 1) :
    ∫ x : ℝ, Real.exp (a * x ^ 2) ∂stdGauss = 1 / Real.sqrt (1 - 2 * a) := by
  have h1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [stdGauss, ProbabilityTheory.integral_gaussianReal_eq_integral_smul h1]
  have hrew : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x • Real.exp (a * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    funext x
    simp only [smul_eq_mul, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrew, integral_const_mul, integral_gaussian ((1 - 2 * a) / 2)]
  have hpos : 0 < 1 - 2 * a := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdiv : Real.pi / ((1 - 2 * a) / 2) = (2 * Real.pi) / (1 - 2 * a) := by
    field_simp [hpos.ne']
  rw [hdiv, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq]

/-- Integrability of `x ↦ exp(a * x²)` under `stdGauss` whenever `2 * a < 1`. -/
theorem integrable_exp_quad_stdGauss {a : ℝ} (ha : 2 * a < 1) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2)) stdGauss := by
  rw [integrable_stdGauss_iff]
  have hrew : (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x * Real.exp (a * x ^ 2)) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * a) / 2) * x ^ 2) := by
    funext x
    simp only [ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hrew]
  exact (integrable_exp_neg_mul_sq (by linarith : 0 < (1 - 2 * a) / 2)).const_mul _

/-- Shift-bound tail integral for `N(0, 1)`: for `2 * a < 1` and `0 ≤ R`,
`∫ x in {x | R < |x|}, exp(a * x²) ∂stdGauss ≤ (1 / √(1 - 2 * a)) * exp(-(1 - 2 * a) / 2 * R²)`. -/
theorem setIntegral_exp_quad_tail_stdGauss {a R : ℝ} (ha : 2 * a < 1) (hR : 0 ≤ R) :
    ∫ x in {x : ℝ | R < |x|}, Real.exp (a * x ^ 2) ∂stdGauss ≤
      (1 / Real.sqrt (1 - 2 * a)) * Real.exp (-((1 - 2 * a) / 2) * R ^ 2) := by
  set c : ℝ := (1 - 2 * a) / 2
  have hc : 0 < c := by dsimp [c]; linarith
  have hmeas_set : MeasurableSet {x : ℝ | R < |x|} :=
    measurableSet_lt measurable_const measurable_abs
  rw [← integral_indicator hmeas_set, stdGauss,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
  have hle_pt : ∀ x : ℝ,
      ProbabilityTheory.gaussianPDFReal 0 1 x •
          ({x : ℝ | R < |x|}.indicator (fun y => Real.exp (a * y ^ 2)) x) ≤
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * R ^ 2) *
          ((Set.Ioi R).indicator (fun y => Real.exp (-c * (y - R) ^ 2)) x +
           (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x) := by
    intro x
    have hpdf : ProbabilityTheory.gaussianPDFReal 0 1 x =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
      simp [ProbabilityTheory.gaussianPDFReal]
    by_cases hx : x ∈ {y : ℝ | R < |y|}
    · rw [Set.indicator_of_mem hx, smul_eq_mul, hpdf]
      have hx' : R < |x| := hx
      have hcomb : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) * Real.exp (a * x ^ 2) =
          (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; dsimp [c]; ring
      rw [hcomb]
      rcases lt_or_ge 0 x with hxpos | hxnonpos
      · have hxR : R < x := by rwa [abs_of_pos hxpos] at hx'
        have hnot : ¬ x < -R := by linarith
        rw [Set.indicator_of_mem (show x ∈ Set.Ioi R from hxR),
          Set.indicator_of_notMem (show x ∉ Set.Iio (-R) from hnot), add_zero]
        have hsq : R ^ 2 + (x - R) ^ 2 ≤ x ^ 2 := by nlinarith
        have hexp : Real.exp (-c * x ^ 2) ≤ Real.exp (-c * R ^ 2) * Real.exp (-c * (x - R) ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * x ^ 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-c * R ^ 2) * Real.exp (-c * (x - R) ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by ring
      · have hxR : x < -R := by rw [abs_of_nonpos hxnonpos] at hx'; linarith
        have hnot : ¬ R < x := by linarith
        rw [Set.indicator_of_notMem (show x ∉ Set.Ioi R from hnot),
          Set.indicator_of_mem (show x ∈ Set.Iio (-R) from hxR), zero_add]
        have hsq : R ^ 2 + (x + R) ^ 2 ≤ x ^ 2 := by nlinarith
        have hexp : Real.exp (-c * x ^ 2) ≤ Real.exp (-c * R ^ 2) * Real.exp (-c * (x + R) ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith)
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * x ^ 2)
            ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-c * R ^ 2) * Real.exp (-c * (x + R) ^ 2)) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = _ := by ring
    · rw [Set.indicator_of_notMem hx, smul_zero]
      have h1 : 0 ≤ (Set.Ioi R).indicator (fun y => Real.exp (-c * (y - R) ^ 2)) x :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
      have h2 : 0 ≤ (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x
      positivity
  have hint_lhs : Integrable (fun x : ℝ => ProbabilityTheory.gaussianPDFReal 0 1 x •
      ({x : ℝ | R < |x|}.indicator (fun y => Real.exp (a * y ^ 2)) x)) volume := by
    have h1 := integrable_stdGauss_iff.mp ((integrable_exp_quad_stdGauss ha).indicator hmeas_set)
    simpa [smul_eq_mul] using h1
  have hint_shift_pos : Integrable (fun y : ℝ => Real.exp (-c * (y - R) ^ 2)) volume := by
    simpa [sub_eq_add_neg] using
      (integrable_exp_neg_mul_sq hc).comp_add_right (-R)
  have hint_shift_neg : Integrable (fun y : ℝ => Real.exp (-c * (y + R) ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hc).comp_add_right R
  have hint_rhs : Integrable (fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * R ^ 2) *
      ((Set.Ioi R).indicator (fun y => Real.exp (-c * (y - R) ^ 2)) x +
       (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x)) volume :=
    ((hint_shift_pos.indicator measurableSet_Ioi).add
      (hint_shift_neg.indicator measurableSet_Iio)).const_mul _
  have hIoi : ∫ x : ℝ, (Set.Ioi R).indicator (fun y => Real.exp (-c * (y - R) ^ 2)) x =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u ^ 2) := by
    have hcomp := MeasureTheory.integral_sub_right_eq_self (μ := volume)
      (fun u : ℝ => (Set.Ioi (0 : ℝ)).indicator (fun z => Real.exp (-c * z ^ 2)) u) R
    rw [← integral_indicator measurableSet_Ioi, ← hcomp]
    congr 1; funext x
    by_cases hx : R < x
    · have hx0 : 0 < x - R := by linarith
      rw [Set.indicator_of_mem (show x ∈ Set.Ioi R from hx),
        Set.indicator_of_mem (show x - R ∈ Set.Ioi (0 : ℝ) from hx0)]
    · have hx0 : ¬ 0 < x - R := by linarith
      rw [Set.indicator_of_notMem (show x ∉ Set.Ioi R from hx),
        Set.indicator_of_notMem (show x - R ∉ Set.Ioi (0 : ℝ) from hx0)]
  have hIio : ∫ x : ℝ, (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x ≤
      ∫ u in (Set.Ioi (0 : ℝ))ᶜ, Real.exp (-c * u ^ 2) := by
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun u : ℝ => (Set.Iio (0 : ℝ)).indicator (fun z => Real.exp (-c * z ^ 2)) u) R
    have heq : ∫ x : ℝ, (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x =
        ∫ u in Set.Iio (0 : ℝ), Real.exp (-c * u ^ 2) := by
      rw [← integral_indicator measurableSet_Iio, ← hcomp]
      congr 1; funext x
      by_cases hx : x < -R
      · have hx0 : x + R < 0 := by linarith
        rw [Set.indicator_of_mem (show x ∈ Set.Iio (-R) from hx),
          Set.indicator_of_mem (show x + R ∈ Set.Iio (0 : ℝ) from hx0)]
      · have hx0 : ¬ x + R < 0 := by linarith
        rw [Set.indicator_of_notMem (show x ∉ Set.Iio (-R) from hx),
          Set.indicator_of_notMem (show x + R ∉ Set.Iio (0 : ℝ) from hx0)]
    rw [heq]
    refine setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le) ?_
    exact Filter.Eventually.of_forall fun u hu => by
      change ¬ (0 : ℝ) < u; exact not_lt.mpr (le_of_lt hu)
  have hsum_gauss :
      (∫ u in Set.Ioi (0 : ℝ), Real.exp (-c * u ^ 2)) +
      (∫ u in (Set.Ioi (0 : ℝ))ᶜ, Real.exp (-c * u ^ 2)) = Real.sqrt (Real.pi / c) := by
    rw [integral_add_compl measurableSet_Ioi (integrable_exp_neg_mul_sq hc), integral_gaussian c]
  have hle_int := integral_mono hint_lhs hint_rhs hle_pt
  rw [integral_const_mul, integral_add (hint_shift_pos.indicator measurableSet_Ioi)
    (hint_shift_neg.indicator measurableSet_Iio)] at hle_int
  have hsum_le :
      (∫ x : ℝ, (Set.Ioi R).indicator (fun y => Real.exp (-c * (y - R) ^ 2)) x) +
      (∫ x : ℝ, (Set.Iio (-R)).indicator (fun y => Real.exp (-c * (y + R) ^ 2)) x) ≤
      Real.sqrt (Real.pi / c) := by
    linarith [hIoi, hIio, hsum_gauss]
  have hconst_nn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * R ^ 2) := by positivity
  calc ∫ x : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 x •
          ({x : ℝ | R < |x|}.indicator (fun y => Real.exp (a * y ^ 2)) x)
      ≤ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-c * R ^ 2) * Real.sqrt (Real.pi / c) :=
        hle_int.trans (mul_le_mul_of_nonneg_left hsum_le hconst_nn)
    _ = (1 / Real.sqrt (1 - 2 * a)) * Real.exp (-c * R ^ 2) := by
        have hpos : 0 < 1 - 2 * a := by linarith
        have hdiv : Real.pi / c = (2 * Real.pi) / (1 - 2 * a) := by
          dsimp [c]; field_simp [hpos.ne']
        rw [hdiv, Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]
        have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hsq]

/-- Exact `B`-dimensional Hubbard–Stratonovich identity for `stdGaussPi B`:
`∫ g, exp(√(2θ) ∑ r, g r * z r) ∂(stdGaussPi B) = exp(θ ∑ r, (z r)²)`. -/
theorem hubbard_stratonovich_pi {B : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (z : Fin B → ℝ) :
    ∫ g : Fin B → ℝ, Real.exp (Real.sqrt (2 * θ) * ∑ r : Fin B, g r * z r) ∂(stdGaussPi B) =
      Real.exp (θ * ∑ r : Fin B, z r ^ 2) := by
  have hrew : (fun g : Fin B → ℝ => Real.exp (Real.sqrt (2 * θ) * ∑ r : Fin B, g r * z r)) =
      fun g : Fin B → ℝ => ∏ r : Fin B, (fun x : ℝ => Real.exp ((Real.sqrt (2 * θ) * z r) * x)) (g r) := by
    funext g
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun r _ => ?_
    congr 1; ring
  rw [hrew, stdGaussPi]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (r : Fin B) (x : ℝ) => Real.exp ((Real.sqrt (2 * θ) * z r) * x))
    (μ := fun _ : Fin B => stdGauss)]
  have hprod : ∏ r : Fin B, ∫ x : ℝ, Real.exp ((Real.sqrt (2 * θ) * z r) * x) ∂stdGauss =
      ∏ r : Fin B, Real.exp (θ * z r ^ 2) := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [integral_exp_mul_stdGauss]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    ring
  rw [hprod, ← Real.exp_sum, Finset.mul_sum]

/-- `lintegral` form of the `B`-dimensional Hubbard–Stratonovich identity. -/
theorem lintegral_hubbard_stratonovich_pi {B : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (z : Fin B → ℝ) :
    ∫⁻ g : Fin B → ℝ,
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * θ) * ∑ r : Fin B, g r * z r)) ∂(stdGaussPi B) =
      ENNReal.ofReal (Real.exp (θ * ∑ r : Fin B, z r ^ 2)) := by
  have hint : Integrable
      (fun g : Fin B → ℝ => Real.exp (Real.sqrt (2 * θ) * ∑ r : Fin B, g r * z r))
      (stdGaussPi B) := by
    have hrew : (fun g : Fin B → ℝ => Real.exp (Real.sqrt (2 * θ) * ∑ r : Fin B, g r * z r)) =
        fun g : Fin B → ℝ => ∏ r : Fin B, Real.exp ((Real.sqrt (2 * θ) * z r) * g r) := by
      funext g; rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun r _ => ?_; congr 1; ring
    rw [hrew, stdGaussPi]
    exact MeasureTheory.Integrable.fintype_prod
      (fun r => integrable_exp_mul_stdGauss (Real.sqrt (2 * θ) * z r))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  rw [hubbard_stratonovich_pi hθ z]

/-! ### 3. Block Hubbard–Stratonovich & Weighted AM–GM reduction -/

/-- For a Rademacher sign `σ ∈ {-1, 1}`, `∫ exp(t * σ) ∂μ = cosh t`. -/
theorem IsRademacherInt.integral_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : Ω → ℤ} (h : IsRademacherInt σ μ) (t : ℝ) :
    ∫ ω, Real.exp (t * (σ ω : ℝ)) ∂μ = Real.cosh t := by
  have hae : ∀ᵐ ω ∂μ, Real.exp (t * (σ ω : ℝ)) = Real.cosh t + (σ ω : ℝ) * Real.sinh t := by
    filter_upwards [h.mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1]
    · push_cast; rw [mul_neg_one, Real.cosh_eq, Real.sinh_eq]; ring
    · push_cast; rw [mul_one, Real.cosh_eq, Real.sinh_eq]; ring
  have hint_sig : Integrable (fun ω => (σ ω : ℝ)) μ := by
    refine Integrable.of_bound
      ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp h.measurable).aestronglyMeasurable
      1 ?_
    filter_upwards [h.mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> simp
  rw [integral_congr_ae hae, integral_add (integrable_const _) (hint_sig.mul_const _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_mul_const, h.mean_zero,
    zero_mul, add_zero]

/-- Single-column expectation under `IsKNBlock`: for any fixed `g : Fin B → ℝ` and `c : ℝ`,
`∫ ω, exp(c * σ_j ω * g (h_j ω)) ∂μ = (1 / B) * ∑ r, cosh(c * g r)`. -/
theorem IsKNBlock.integral_exp_col {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (j : Fin m) (c : ℝ) (g : Fin B → ℝ) :
    ∫ ω, Real.exp (c * (σ j ω : ℝ) * g (h j ω)) ∂μ =
      (1 / (B : ℝ)) * ∑ r : Fin B, Real.cosh (c * g r) := by
  have hdecomp : (fun ω => Real.exp (c * (σ j ω : ℝ) * g (h j ω))) =
      fun ω => ∑ r : Fin B,
        (if h j ω = r then (1 : ℝ) else 0) * Real.exp ((c * g r) * (σ j ω : ℝ)) := by
    funext ω
    rw [Finset.sum_eq_single (h j ω)]
    · simp only [↓reduceIte, one_mul]; congr 1; ring
    · intro r _ hr; simp [Ne.symm hr]
    · intro habs; exact absurd (Finset.mem_univ _) habs
  rw [hdecomp]
  have hint_r : ∀ r : Fin B, Integrable (fun ω =>
      (if h j ω = r then (1 : ℝ) else 0) * Real.exp ((c * g r) * (σ j ω : ℝ))) μ := by
    intro r
    have hmeas : Measurable (fun ω =>
        (if h j ω = r then (1 : ℝ) else 0) * Real.exp ((c * g r) * (σ j ω : ℝ))) :=
      ((Measurable.of_discrete (f := fun b : Fin B => if b = r then (1 : ℝ) else 0)).comp
        (hB.hash_unif j).measurable).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp
            (hB.sign_rad j).measurable)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (Real.exp |c * g r|) ?_
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |(if h j ω = r then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |Real.exp ((c * g r) * (σ j ω : ℝ))| ≤ Real.exp |c * g r| := by
      rw [abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      rcases hω with hσ | hσ <;> rw [hσ] <;> push_cast
      · rw [mul_neg_one]; exact neg_le_abs _
      · rw [mul_one]; exact le_abs_self _
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by linarith)
  rw [integral_finsetSum _ (fun r _ => hint_r r)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hind : IndepFun (fun ω => if h j ω = r then (1 : ℝ) else 0)
      (fun ω => Real.exp ((c * g r) * (σ j ω : ℝ))) μ :=
    (hB.indep_hash_sign_col j).comp (φ := fun b : Fin B => if b = r then (1 : ℝ) else 0)
      (ψ := fun z : ℤ => Real.exp ((c * g r) * (z : ℝ)))
      Measurable.of_discrete Measurable.of_discrete
  rw [hind.integral_fun_mul_eq_mul_integral
    ((Measurable.of_discrete (f := fun b : Fin B => if b = r then (1 : ℝ) else 0)).comp
      (hB.hash_unif j).measurable).aestronglyMeasurable
    ((Measurable.of_discrete (f := fun z : ℤ => Real.exp ((c * g r) * (z : ℝ)))).comp
      (hB.sign_rad j).measurable).aestronglyMeasurable]
  have h1 : ∫ ω, (if h j ω = r then (1 : ℝ) else 0) ∂μ = 1 / (B : ℝ) := by
    have heq : (fun ω => if h j ω = r then (1 : ℝ) else 0) =
        (h j ⁻¹' {r}).indicator (1 : Ω → ℝ) := by
      funext ω; by_cases hx : h j ω = r <;> simp [hx]
    rw [heq, integral_indicator_one ((hB.hash_unif j).measurable (measurableSet_singleton r))]
    exact (hB.hash_unif j).prob_eq r
  rw [h1, (hB.sign_rad j).integral_exp]

/-- Exact block Hubbard–Stratonovich identity in `ENNReal`:
`∫⁻ ω, ofReal(exp(θ * Y_b(u)(ω))) ∂μ = ∫⁻ g, ofReal(∏ j, (1/B) ∑ r, cosh(√(2θ) u_j g_r)) ∂(stdGaussPi B)`. -/
theorem IsKNBlock.lintegral_exp_energy_eq_gauss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u : Fin m → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * knBlockEnergy h σ u ω)) ∂μ =
      ∫⁻ g : Fin B → ℝ,
        ENNReal.ofReal (∏ j : Fin m, (1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ) * u j * g r)) ∂(stdGaussPi B) := by
  have hpt : ∀ ω : Ω,
      ENNReal.ofReal (Real.exp (θ * knBlockEnergy h σ u ω)) =
        ∫⁻ g : Fin B → ℝ,
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * θ) *
            ∑ j : Fin m, (σ j ω : ℝ) * u j * g (h j ω))) ∂(stdGaussPi B) := by
    intro ω
    let z : Fin B → ℝ := fun r => ∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * u j else 0
    have hz : knBlockEnergy h σ u ω = ∑ r : Fin B, z r ^ 2 := rfl
    rw [hz, ← lintegral_hubbard_stratonovich_pi hθ z]
    refine lintegral_congr fun g => ?_
    congr 2
    have hswap : ∑ r : Fin B, g r * z r = ∑ j : Fin m, (σ j ω : ℝ) * u j * g (h j ω) := by
      simp only [z, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (h j ω)]
      · simp only [↓reduceIte]; ring
      · intro r _ hr; simp [Ne.symm hr]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [hswap]
  simp_rw [hpt]
  have hmeas_unc : Measurable (Function.uncurry fun (ω : Ω) (g : Fin B → ℝ) =>
      ENNReal.ofReal (Real.exp (Real.sqrt (2 * θ) *
        ∑ j : Fin m, (σ j ω : ℝ) * u j * g (h j ω)))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)))
    have hsig : Measurable (fun p : Ω × (Fin B → ℝ) => (σ j p.1 : ℝ) * u j) :=
      (((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp
        (hB.sign_rad j).measurable).comp measurable_fst).mul measurable_const
    have hgh : Measurable (fun p : Ω × (Fin B → ℝ) => p.2 (h j p.1)) := by
      have hrew : (fun p : Ω × (Fin B → ℝ) => p.2 (h j p.1)) =
          fun p => ∑ r : Fin B, (if h j p.1 = r then (1 : ℝ) else 0) * p.2 r := by
        funext p
        rw [Finset.sum_eq_single (h j p.1)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hrew]
      exact Finset.measurable_sum _ fun r _ =>
        (((Measurable.of_discrete (f := fun b : Fin B => if b = r then (1 : ℝ) else 0)).comp
          (hB.hash_unif j).measurable).comp measurable_fst).mul
          ((measurable_pi_apply r).comp measurable_snd)
    exact hsig.mul hgh
  rw [lintegral_lintegral_swap hmeas_unc.aemeasurable]
  refine lintegral_congr fun g => ?_
  have hprod_eq : (fun ω => Real.exp (Real.sqrt (2 * θ) *
      ∑ j : Fin m, (σ j ω : ℝ) * u j * g (h j ω))) =
      fun ω => ∏ j : Fin m, Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω)) := by
    funext ω
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1; ring
  have hcol_meas : ∀ j : Fin m, Measurable (fun ω =>
      Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω))) := fun j =>
    (Measurable.of_discrete (f := fun p : Fin B × ℤ =>
      Real.exp ((Real.sqrt (2 * θ) * u j) * (p.2 : ℝ) * g p.1))).comp
      ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable)
  have hcol_indep : iIndepFun (fun j : Fin m => fun ω =>
      Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω))) μ :=
    hB.iIndepFun_pair.comp
      (fun j (p : Fin B × ℤ) => Real.exp ((Real.sqrt (2 * θ) * u j) * (p.2 : ℝ) * g p.1))
      (fun _ => Measurable.of_discrete)
  have hbound : ∃ C : ℝ, ∀ᵐ ω ∂μ,
      ‖∏ j : Fin m, Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω))‖ ≤ C := by
    let M_g : ℝ := ∑ r : Fin B, |g r|
    refine ⟨∏ j : Fin m, Real.exp (Real.sqrt (2 * θ) * |u j| * M_g), ?_⟩
    have hae_all : ∀ᵐ ω ∂μ, ∀ j : Fin m, σ j ω = -1 ∨ σ j ω = 1 :=
      ae_all_iff.mpr fun j => (hB.sign_rad j).mem
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun j _ => Real.exp_le_exp.mpr ?_
    have hgr : |g (h j ω)| ≤ M_g :=
      Finset.single_le_sum (f := fun r : Fin B => |g r|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ (h j ω))
    have hsig1 : |(σ j ω : ℝ)| = 1 := by
      rcases hω j with h1 | h1 <;> rw [h1] <;> simp
    have habs : |(Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω)| ≤
        Real.sqrt (2 * θ) * |u j| * M_g := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hsig1, mul_one]
      exact mul_le_mul_of_nonneg_left hgr (by positivity)
    exact (le_abs_self _).trans habs
  obtain ⟨C, hC⟩ := hbound
  have hint_prod : Integrable (fun ω =>
      ∏ j : Fin m, Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω))) μ :=
    Integrable.of_bound (Finset.measurable_prod _ fun j _ => hcol_meas j).aestronglyMeasurable C hC
  have hprod_pt : ∀ ω, Real.exp (Real.sqrt (2 * θ) *
      ∑ j : Fin m, (σ j ω : ℝ) * u j * g (h j ω)) =
      ∏ j : Fin m, Real.exp ((Real.sqrt (2 * θ) * u j) * (σ j ω : ℝ) * g (h j ω)) :=
    congrFun hprod_eq
  simp_rw [hprod_pt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
  rw [hcol_indep.integral_fun_prod_eq_prod_integral (fun j => (hcol_meas j).aestronglyMeasurable)]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  exact hB.integral_exp_col j (Real.sqrt (2 * θ) * u j) g

/-- **Weighted AM–GM reduction to equal-weight vectors (eliminates ambient dimension `m`):**
For any unit vector `u` (`∑ u_j² = 1`) and any uniform bound `M ≥ 0` over `t ∈ (0, 1]`,
`∫⁻ ω, ofReal(exp(θ * Y_b(u))) ∂μ ≤ ofReal M`. -/
theorem knBlock_mgf_le_sup_equal_weight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u : Fin m → ℝ) (hu : ∑ j : Fin m, u j ^ 2 = 1)
    {θ M : ℝ} (hθ : 0 ≤ θ) (_hM : 0 ≤ M)
    (hunif : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∫⁻ g : Fin B → ℝ,
        ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ * t) * g r)) ^ (1 / t)) ∂(stdGaussPi B) ≤
      ENNReal.ofReal M) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * knBlockEnergy h σ u ω)) ∂μ ≤ ENNReal.ofReal M := by
  rw [hB.lintegral_exp_energy_eq_gauss u hθ]
  by_cases hB0 : B = 0
  · subst hB0
    have hm : ∃ j : Fin m, u j ^ 2 ≠ 0 := by
      by_contra hall; push Not at hall
      have : ∑ j : Fin m, u j ^ 2 = 0 := Finset.sum_eq_zero fun j _ => hall j
      linarith
    obtain ⟨j0, _⟩ := hm
    have hm0 : m ≠ 0 := (Fin.pos j0).ne'
    have hzero : ∀ g : Fin 0 → ℝ,
        (∏ j : Fin m, (1 / ((0 : ℕ) : ℝ)) * ∑ r : Fin 0,
          Real.cosh (Real.sqrt (2 * θ) * u j * g r)) = 0 := fun g => by
      simp [zero_pow hm0]
    simp_rw [hzero, ENNReal.ofReal_zero, lintegral_zero]
    exact zero_le
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB0)
  let S : Finset (Fin m) := Finset.univ.filter (fun j => u j ≠ 0)
  have hS_sum : ∑ j ∈ S, u j ^ 2 = 1 := by
    rw [← hu]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
    simp [hj]
  have hpt : ∀ g : Fin B → ℝ,
      ENNReal.ofReal (∏ j : Fin m, (1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ) * u j * g r)) ≤
      ∑ j ∈ S, ENNReal.ofReal (u j ^ 2) *
        ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) := by
    intro g
    have hprod_S : (∏ j : Fin m, (1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ) * u j * g r)) =
        ∏ j ∈ S, (1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r) := by
      have h1 : (∏ j : Fin m, (1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ) * u j * g r)) =
          ∏ j ∈ S, (1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ) * u j * g r) := by
        symm
        refine Finset.prod_subset (Finset.filter_subset _ _) fun j _ hj => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj
        simp [hj, hBpos.ne']
      rw [h1]
      refine Finset.prod_congr rfl fun j _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsq : Real.sqrt (2 * θ * u j ^ 2) = Real.sqrt (2 * θ) * |u j| := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_sq_eq_abs]
      rw [hsq]
      rcases le_total 0 (u j) with hpos | hneg
      · rw [abs_of_nonneg hpos]
      · rw [abs_of_nonpos hneg]
        have : Real.sqrt (2 * θ) * -u j * g r = -(Real.sqrt (2 * θ) * u j * g r) := by ring
        rw [this, Real.cosh_neg]
    rw [hprod_S]
    have hF_nn : ∀ j ∈ S, 0 ≤ (1 / (B : ℝ)) * ∑ r : Fin B,
        Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r) := fun j _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => (Real.cosh_pos _).le)
    have hamgm : (∏ j ∈ S, (1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ≤
        ∑ j ∈ S, u j ^ 2 *
          (((1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) := by
      have hrew : (∏ j ∈ S, (1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) =
          ∏ j ∈ S, (((1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) ^ (u j ^ 2) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have huj0 : u j ^ 2 ≠ 0 := pow_ne_zero 2 (Finset.mem_filter.mp hj).2
        rw [← Real.rpow_mul (hF_nn j hj), one_div_mul_cancel huj0, Real.rpow_one]
      rw [hrew]
      exact Real.geom_mean_le_arith_mean_weighted S (fun j => u j ^ 2)
        (fun j => ((1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2))
        (fun j _ => sq_nonneg _) hS_sum
        (fun j hj => Real.rpow_nonneg (hF_nn j hj) _)
    calc ENNReal.ofReal (∏ j ∈ S, (1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r))
        ≤ ENNReal.ofReal (∑ j ∈ S, u j ^ 2 *
            (((1 / (B : ℝ)) * ∑ r : Fin B,
              Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2))) :=
          ENNReal.ofReal_le_ofReal hamgm
      _ = ∑ j ∈ S, ENNReal.ofReal (u j ^ 2) *
            ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
              Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j hj =>
            mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hF_nn j hj) _))]
          refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (sq_nonneg _)
  calc ∫⁻ g : Fin B → ℝ,
          ENNReal.ofReal (∏ j : Fin m, (1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ) * u j * g r)) ∂(stdGaussPi B)
      ≤ ∫⁻ g : Fin B → ℝ, ∑ j ∈ S, ENNReal.ofReal (u j ^ 2) *
          ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) ∂(stdGaussPi B) :=
        lintegral_mono hpt
    _ = ∑ j ∈ S, ENNReal.ofReal (u j ^ 2) *
          ∫⁻ g : Fin B → ℝ, ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
            Real.cosh (Real.sqrt (2 * θ * u j ^ 2) * g r)) ^ (1 / u j ^ 2)) ∂(stdGaussPi B) := by
        rw [lintegral_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => lintegral_const_mul _ ?_
          exact ENNReal.measurable_ofReal.comp ((Measurable.pow_const
            (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
              Real.continuous_cosh.measurable.comp (measurable_const.mul (measurable_pi_apply r))))
            _))
        · intro j _
          exact measurable_const.mul (ENNReal.measurable_ofReal.comp ((Measurable.pow_const
            (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
              Real.continuous_cosh.measurable.comp (measurable_const.mul (measurable_pi_apply r))))
            _)))
    _ ≤ ∑ j ∈ S, ENNReal.ofReal (u j ^ 2) * ENNReal.ofReal M := by
        refine Finset.sum_le_sum fun j hj => mul_le_mul_right ?_ _
        have huj_pos : 0 < u j ^ 2 := sq_pos_of_ne_zero (Finset.mem_filter.mp hj).2
        have huj_le : u j ^ 2 ≤ 1 := by
          rw [← hS_sum]
          exact Finset.single_le_sum (f := fun k => u k ^ 2) (fun _ _ => sq_nonneg _) hj
        exact hunif (u j ^ 2) huj_pos huj_le
    _ = (∑ j ∈ S, ENNReal.ofReal (u j ^ 2)) * ENNReal.ofReal M := by rw [Finset.sum_mul]
    _ = ENNReal.ofReal M := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), hS_sum,
          ENNReal.ofReal_one, one_mul]

/-! ### 4. Light regime (`0 < t ≤ 1/9`) & Heavy regime (`1/9 < t ≤ 1`) at `θ = 2, B = 32` -/

/-- **Light regime (`0 < t ≤ 1/9`):** 2-piece closed-form Gaussian bound at `B = 32, θ = 2`:
`∫⁻ g, ofReal(((1/32) ∑ r, cosh(√(4t) g r))^(1/t)) ∂(stdGaussPi 32) ≤ ofReal((29/25)^32)`. -/
theorem light_regime_bound_32 {t : ℝ} (ht0 : 0 < t) (ht9 : t ≤ 1 / 9) :
    ∫⁻ g : Fin 32 → ℝ,
        ENNReal.ofReal (((1 / (32 : ℝ)) * ∑ r : Fin 32,
          Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)) ∂(stdGaussPi 32) ≤
      ENNReal.ofReal ((29 / 25 : ℝ) ^ 32) := by
  let ψ : ℝ → ℝ := fun x =>
    Real.exp ((1 / 9 : ℝ) * x ^ 2) +
      ({y : ℝ | (4 : ℝ) < |y|}.indicator (fun y => Real.exp ((1 / 4 : ℝ) * y ^ 2)) x)
  -- Pointwise bound: `((1/32) ∑ cosh(√(4t) g r))^(1/t) ≤ ∏ r, ψ (g r)`.
  have hpt : ∀ g : Fin 32 → ℝ,
      ((1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t) ≤
        ∏ r : Fin 32, ψ (g r) := by
    intro g
    have hsum_rew : (1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r) =
        1 + ∑ r : Fin 32, (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32 := by
      have hcard : ∑ _r : Fin 32, (1 : ℝ) = 32 := by simp
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hcard]
      ring
    have hnn_term : ∀ r ∈ (Finset.univ : Finset (Fin 32)),
        0 ≤ (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32 := fun r _ =>
      div_nonneg (by linarith [one_le_cosh_real (Real.sqrt (2 * 2 * t) * g r)]) (by norm_num)
    have hprod_le : (1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r) ≤
        ∏ r : Fin 32, (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) := by
      rw [hsum_rew]
      exact one_add_sum_le_prod_one_add Finset.univ _ hnn_term
    have hbase_nn : 0 ≤ (1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => (Real.cosh_pos _).le)
    have hfac_nn : ∀ r : Fin 32, 0 ≤ 1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32 :=
      fun r => by linarith [hnn_term r (Finset.mem_univ r)]
    have hpow_le : ((1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t) ≤
        ∏ r : Fin 32, (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t) := by
      calc ((1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)
          ≤ (∏ r : Fin 32, (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32)) ^ (1 / t) :=
            Real.rpow_le_rpow hbase_nn hprod_le (by positivity)
        _ = ∏ r : Fin 32, (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t) :=
            (Real.finsetProd_rpow Finset.univ _ (fun r _ => hfac_nn r) (1 / t)).symm
    refine hpow_le.trans (Finset.prod_le_prod (fun r _ => Real.rpow_nonneg (hfac_nn r) _) fun r _ => ?_)
    have hsq_arg : (Real.sqrt (2 * 2 * t) * g r) ^ 2 = 4 * t * g r ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    by_cases hgr : |g r| ≤ 4
    · -- `|g r| ≤ 4` and `t ≤ 1/9` ⇒ `|√(4t) * g r| ≤ 8/3`, so factor `≤ exp((g r)² / 9)`.
      have harg_le : |Real.sqrt (2 * 2 * t) * g r| ≤ 8 / 3 := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hsqrt : Real.sqrt (2 * 2 * t) ≤ 2 / 3 := by
          rw [Real.sqrt_le_iff]
          exact ⟨by norm_num, by nlinarith⟩
        nlinarith [abs_nonneg (g r)]
      have h1 := one_add_cosh_div32_le_exp_sq_div36 harg_le
      rw [hsq_arg] at h1
      have h2 : (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t) ≤
          Real.exp (g r ^ 2 / 9) := by
        calc (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t)
            ≤ (Real.exp (4 * t * g r ^ 2 / 36)) ^ (1 / t) :=
              Real.rpow_le_rpow (hfac_nn r) h1 (by positivity)
          _ = Real.exp ((4 * t * g r ^ 2 / 36) * (1 / t)) := (Real.exp_mul _ _).symm
          _ = Real.exp (g r ^ 2 / 9) := by congr 1; field_simp [ht0.ne']; ring
      have hind_nn : 0 ≤ ({y : ℝ | (4 : ℝ) < |y|}.indicator (fun y => Real.exp ((1 / 4 : ℝ) * y ^ 2)) (g r)) :=
        Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      dsimp [ψ]
      have h9 : (1 / 9 : ℝ) * g r ^ 2 = g r ^ 2 / 9 := by ring
      rw [h9]; linarith
    · -- `|g r| > 4`: global bound gives factor `≤ exp((g r)² / 4)`.
      push Not at hgr
      have h1 := one_add_cosh_div32_le_exp_sq_div16 (Real.sqrt (2 * 2 * t) * g r)
      rw [hsq_arg] at h1
      have h2 : (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t) ≤
          Real.exp (g r ^ 2 / 4) := by
        calc (1 + (Real.cosh (Real.sqrt (2 * 2 * t) * g r) - 1) / 32) ^ (1 / t)
            ≤ (Real.exp (4 * t * g r ^ 2 / 16)) ^ (1 / t) :=
              Real.rpow_le_rpow (hfac_nn r) h1 (by positivity)
          _ = Real.exp ((4 * t * g r ^ 2 / 16) * (1 / t)) := (Real.exp_mul _ _).symm
          _ = Real.exp (g r ^ 2 / 4) := by congr 1; field_simp [ht0.ne']; ring
      have hmem : g r ∈ {y : ℝ | (4 : ℝ) < |y|} := hgr
      dsimp [ψ]
      rw [Set.indicator_of_mem hmem]
      have h4 : (1 / 4 : ℝ) * g r ^ 2 = g r ^ 2 / 4 := by ring
      rw [h4]
      linarith [Real.exp_pos ((1 / 9 : ℝ) * g r ^ 2)]
  -- Integrate `∏ r, ψ (g r)` over `stdGaussPi 32`!
  have hmeas_tail : MeasurableSet {y : ℝ | (4 : ℝ) < |y|} :=
    measurableSet_lt measurable_const measurable_abs
  have hint_ψ : Integrable ψ stdGauss :=
    (integrable_exp_quad_stdGauss (a := 1 / 9) (by norm_num)).add
      ((integrable_exp_quad_stdGauss (a := 1 / 4) (by norm_num)).indicator hmeas_tail)
  have hint_prod : Integrable (fun g : Fin 32 → ℝ => ∏ r : Fin 32, ψ (g r)) (stdGaussPi 32) := by
    rw [stdGaussPi]
    exact MeasureTheory.Integrable.fintype_prod (fun _ : Fin 32 => hint_ψ)
  have hψ_nn : ∀ x : ℝ, 0 ≤ ψ x := fun x =>
    add_nonneg (Real.exp_pos _).le (Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) x)
  have h1d_bound : ∫ x : ℝ, ψ x ∂stdGauss ≤ 29 / 25 := by
    have h1 : ∫ x : ℝ, ψ x ∂stdGauss =
        (∫ x : ℝ, Real.exp ((1 / 9 : ℝ) * x ^ 2) ∂stdGauss) +
        (∫ x in {y : ℝ | (4 : ℝ) < |y|}, Real.exp ((1 / 4 : ℝ) * x ^ 2) ∂stdGauss) := by
      dsimp only [ψ]
      rw [integral_add (integrable_exp_quad_stdGauss (a := 1 / 9) (by norm_num))
        ((integrable_exp_quad_stdGauss (a := 1 / 4) (by norm_num)).indicator hmeas_tail),
        integral_indicator hmeas_tail]
    rw [h1, integral_exp_quad_stdGauss (a := 1 / 9) (by norm_num)]
    have htail := setIntegral_exp_quad_tail_stdGauss (a := 1 / 4) (R := 4) (by norm_num) (by norm_num)
    -- Bound `1 / √(7/9) = 3 / √7 ≤ 1134 / 1000` and `(1 / √(1/2)) * exp(-4) = √2 * exp(-4) ≤ 26 / 1000`.
    have ht0 : 1 / Real.sqrt (1 - 2 * (1 / 9 : ℝ)) ≤ 1134 / 1000 := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (1 : ℝ) ^ 2 ≤ ((1134 / 1000 : ℝ) * Real.sqrt (1 - 2 * (1 / 9 : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (1 - 2 * (1 / 9 : ℝ))]
    have ht1 : (1 / Real.sqrt (1 - 2 * (1 / 4 : ℝ))) * Real.exp (-((1 - 2 * (1 / 4 : ℝ)) / 2) * (4 : ℝ) ^ 2) ≤
        26 / 1000 := by
      have hsqrt2 : 1 / Real.sqrt (1 - 2 * (1 / 4 : ℝ)) ≤ 1415 / 1000 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
        have hsq : (1 : ℝ) ^ 2 ≤ ((1415 / 1000 : ℝ) * Real.sqrt (1 - 2 * (1 / 4 : ℝ))) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [Real.sqrt_nonneg (1 - 2 * (1 / 4 : ℝ))]
      have hexp4 : Real.exp (-((1 - 2 * (1 / 4 : ℝ)) / 2) * (4 : ℝ) ^ 2) ≤ 10 / 545 := by
        have hrew : -((1 - 2 * (1 / 4 : ℝ)) / 2) * (4 : ℝ) ^ 2 = -(4 : ℝ) := by norm_num
        rw [hrew, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        have hinv : (10 / 545 : ℝ)⁻¹ = 545 / 10 := by norm_num
        have h4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hinv, h4]
        calc (545 / 10 : ℝ) ≤ (2.718281 : ℝ) ^ 4 := by norm_num
          _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718281.le 4
      have hmul := mul_le_mul hsqrt2 hexp4 (Real.exp_pos _).le (by norm_num)
      exact hmul.trans (by norm_num)
    linarith
  have hint_eq : ∫ g : Fin 32 → ℝ, ∏ r : Fin 32, ψ (g r) ∂(stdGaussPi 32) ≤ (29 / 25 : ℝ) ^ 32 := by
    rw [stdGaussPi, MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin 32) (x : ℝ) => ψ x) (μ := fun _ : Fin 32 => stdGauss)]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (integral_nonneg hψ_nn) h1d_bound 32
  calc ∫⁻ g : Fin 32 → ℝ,
          ENNReal.ofReal (((1 / (32 : ℝ)) * ∑ r : Fin 32,
            Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)) ∂(stdGaussPi 32)
      ≤ ∫⁻ g : Fin 32 → ℝ, ENNReal.ofReal (∏ r : Fin 32, ψ (g r)) ∂(stdGaussPi 32) :=
        lintegral_mono fun g => ENNReal.ofReal_le_ofReal (hpt g)
    _ = ENNReal.ofReal (∫ g : Fin 32 → ℝ, ∏ r : Fin 32, ψ (g r) ∂(stdGaussPi 32)) :=
        (ofReal_integral_eq_lintegral_ofReal hint_prod
          (Filter.Eventually.of_forall fun g => Finset.prod_nonneg fun r _ => hψ_nn (g r))).symm
    _ ≤ ENNReal.ofReal ((29 / 25 : ℝ) ^ 32) := ENNReal.ofReal_le_ofReal hint_eq

/-! #### Heavy regime (`1/9 < t ≤ 1`): finite combinatorial MGF & 4-line martingale induction -/

/-- Sign map `Bool → {-1, +1}` for the finite combinatorial MGF expansion. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Exact finite average `M_m(α) = E_{h, s}[exp(α ∑_r (∑_{j : h j = r} s j)²)]` for `m`
equal-weight columns into `B` buckets. -/
noncomputable def knFinMGF (B m : ℕ) (α : ℝ) : ℝ :=
  (1 / (2 * (B : ℝ)) ^ m) *
    ∑ h : Fin m → Fin B, ∑ s : Fin m → Bool,
      Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h j = r then boolSign (s j) else 0) ^ 2)

/-- Exact Gaussian integral of `((1/B) ∑ cosh(√(2α) g r))^m` equals `knFinMGF B m α`. -/
theorem lintegral_cosh_pow_eq_knFinMGF {B : ℕ} (hB : 0 < B) (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    ∫⁻ g : Fin B → ℝ,
        ENNReal.ofReal (((1 / (B : ℝ)) * ∑ r : Fin B,
          Real.cosh (Real.sqrt (2 * α) * g r)) ^ m) ∂(stdGaussPi B) =
      ENNReal.ofReal (knFinMGF B m α) := by
  -- Expand `(1/B) ∑_r cosh(√(2α) g r) = (1/(2B)) ∑_{p : Fin B × Bool} exp(√(2α) * boolSign p.2 * g p.1)`.
  have hbase : ∀ g : Fin B → ℝ,
      (1 / (B : ℝ)) * ∑ r : Fin B, Real.cosh (Real.sqrt (2 * α) * g r) =
        (1 / (2 * (B : ℝ))) * ∑ p : Fin B × Bool,
          Real.exp (Real.sqrt (2 * α) * boolSign p.2 * g p.1) := by
    intro g
    rw [Fintype.sum_prod_type]
    have hinner : ∀ r : Fin B,
        ∑ b : Bool, Real.exp (Real.sqrt (2 * α) * boolSign b * g r) =
          2 * Real.cosh (Real.sqrt (2 * α) * g r) := by
      intro r
      rw [Fintype.sum_bool]
      simp only [boolSign, ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]
      have h1 : Real.sqrt (2 * α) * 1 * g r = Real.sqrt (2 * α) * g r := by ring
      have h2 : Real.sqrt (2 * α) * -1 * g r = -(Real.sqrt (2 * α) * g r) := by ring
      rw [h1, h2]; ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hB0 : (B : ℝ) ≠ 0 := (Nat.cast_pos.mpr hB).ne'
    field_simp [hB0]
  -- Raise to power `m` and switch to `(h : Fin m → Fin B, s : Fin m → Bool)`.
  have hpow : ∀ g : Fin B → ℝ,
      ((1 / (B : ℝ)) * ∑ r : Fin B, Real.cosh (Real.sqrt (2 * α) * g r)) ^ m =
        (1 / (2 * (B : ℝ)) ^ m) *
          ∑ h : Fin m → Fin B, ∑ s : Fin m → Bool,
            Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
              g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0)) := by
    intro g
    rw [hbase g, mul_pow, one_div_pow, Fintype.sum_pow]
    congr 1
    rw [← Fintype.sum_prod_type']
    let ePair : (Fin m → Fin B × Bool) ≃ (Fin m → Fin B) × (Fin m → Bool) :=
      { toFun := fun φ => (fun j => (φ j).1, fun j => (φ j).2)
        invFun := fun p j => (p.1 j, p.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Fintype.sum_equiv ePair _ _ fun φ => ?_
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    have hswap : ∑ r : Fin B, g r * (∑ j : Fin m, if (φ j).1 = r then boolSign (φ j).2 else 0) =
        ∑ j : Fin m, boolSign (φ j).2 * g (φ j).1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (φ j).1]
      · simp only [↓reduceIte]; ring
      · intro r _ hr; simp [Ne.symm hr]
      · intro habs; exact absurd (Finset.mem_univ _) habs
    rw [← Finset.mul_sum]
    dsimp [ePair]
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpow]
  have hterm_nn : ∀ (g : Fin B → ℝ) (h : Fin m → Fin B) (s : Fin m → Bool),
      0 ≤ Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
        g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0)) :=
    fun _ _ _ => (Real.exp_pos _).le
  have hrew_enn : ∀ g : Fin B → ℝ,
      ENNReal.ofReal ((1 / (2 * (B : ℝ)) ^ m) *
        ∑ h : Fin m → Fin B, ∑ s : Fin m → Bool,
          Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
            g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0))) =
      ENNReal.ofReal (1 / (2 * (B : ℝ)) ^ m) *
        ∑ h : Fin m → Fin B, ∑ s : Fin m → Bool,
          ENNReal.ofReal (Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
            g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0))) := by
    intro g
    rw [ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg fun s _ => hterm_nn g h s)]
    refine Finset.sum_congr rfl fun h _ =>
      ENNReal.ofReal_sum_of_nonneg (fun s _ => hterm_nn g h s)
  simp_rw [hrew_enn]
  have hmeas_term : ∀ (h : Fin m → Fin B) (s : Fin m → Bool),
      Measurable (fun g : Fin B → ℝ =>
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
          g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0)))) := fun h s =>
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
        (measurable_pi_apply r).mul measurable_const)))
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun h _ =>
    Finset.measurable_sum _ fun s _ => hmeas_term h s)]
  rw [lintegral_finsetSum _ (fun h _ => Finset.measurable_sum _ fun s _ => hmeas_term h s)]
  have hinner_int : ∀ h : Fin m → Fin B,
      ∫⁻ g : Fin B → ℝ, ∑ s : Fin m → Bool,
        ENNReal.ofReal (Real.exp (Real.sqrt (2 * α) * ∑ r : Fin B,
          g r * (∑ j : Fin m, if h j = r then boolSign (s j) else 0))) ∂(stdGaussPi B) =
      ∑ s : Fin m → Bool,
        ENNReal.ofReal (Real.exp (α * ∑ r : Fin B,
          (∑ j : Fin m, if h j = r then boolSign (s j) else 0) ^ 2)) := by
    intro h
    rw [lintegral_finsetSum _ (fun s _ => hmeas_term h s)]
    refine Finset.sum_congr rfl fun s _ => lintegral_hubbard_stratonovich_pi hα _
  simp_rw [hinner_int]
  unfold knFinMGF
  rw [ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun h _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)]
  refine Finset.sum_congr rfl fun h _ =>
    (ENNReal.ofReal_sum_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm

/-- **4-line martingale induction step:**
`knFinMGF B (m + 1) α ≤ exp α * (1 + (cosh(2αm) - 1) / B) * knFinMGF B m α`. -/
theorem knFinMGF_succ_le {B : ℕ} (hB : 0 < B) (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    knFinMGF B (m + 1) α ≤
      Real.exp α * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ)) * knFinMGF B m α := by
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
  unfold knFinMGF
  -- Split `Fin (m + 1) → _` into head `×` tail via `Fin.consEquiv`.
  have hsplit_sum :
      (∑ h : Fin (m + 1) → Fin B, ∑ s : Fin (m + 1) → Bool,
        Real.exp (α * ∑ r : Fin B, (∑ j : Fin (m + 1), if h j = r then boolSign (s j) else 0) ^ 2)) =
      ∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
        Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) *
        (2 * Real.exp α * ∑ r0 : Fin B,
          Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0))) := by
    let eH : (Fin (m + 1) → Fin B) ≃ Fin B × (Fin m → Fin B) :=
      { toFun := fun h => (h 0, Fin.tail h)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun h => Fin.cons_self_tail h
        right_inv := fun ⟨a, f⟩ => by simp }
    let eS : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun s => (s 0, Fin.tail s)
        invFun := fun q => Fin.cons q.1 q.2
        left_inv := fun s => Fin.cons_self_tail s
        right_inv := fun ⟨a, f⟩ => by simp }
    rw [Fintype.sum_equiv eH _ (fun p : Fin B × (Fin m → Fin B) => ∑ s : Fin (m + 1) → Bool,
        Real.exp (α * ∑ r : Fin B,
          (∑ j : Fin (m + 1), if (Fin.cons p.1 p.2 : Fin (m + 1) → Fin B) j = r then boolSign (s j) else 0) ^ 2))
        (fun h => by dsimp [eH]; simp only [Fin.cons_self_tail])]
    have hinner_eq : ∀ p : Fin B × (Fin m → Fin B),
        (∑ s : Fin (m + 1) → Bool,
          Real.exp (α * ∑ r : Fin B,
            (∑ j : Fin (m + 1), if (Fin.cons p.1 p.2 : Fin (m + 1) → Fin B) j = r then boolSign (s j) else 0) ^ 2)) =
        ∑ q : Bool × (Fin m → Bool),
          Real.exp (α * ∑ r : Fin B,
            (∑ j : Fin (m + 1),
              if (Fin.cons p.1 p.2 : Fin (m + 1) → Fin B) j = r then
                boolSign ((Fin.cons q.1 q.2 : Fin (m + 1) → Bool) j) else 0) ^ 2) := fun p =>
      Fintype.sum_equiv eS _ _ (fun s => by dsimp [eS]; simp only [Fin.cons_self_tail])
    simp_rw [hinner_eq]
    simp_rw [Fintype.sum_prod_type]
    -- Reorder sums: `∑ h', ∑ s', ∑ r0, ∑ b0`.
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h' _ => ?_
    let term : Fin B → Bool → (Fin m → Bool) → ℝ := fun r0 b0 s' =>
      Real.exp (α * ∑ r : Fin B,
        (∑ j : Fin (m + 1),
          if (Fin.cons r0 h' : Fin (m + 1) → Fin B) j = r then
            boolSign ((Fin.cons b0 s' : Fin (m + 1) → Bool) j) else 0) ^ 2)
    have hswap1 :
        (∑ r0 : Fin B, ∑ b0 : Bool, ∑ s' : Fin m → Bool, term r0 b0 s') =
        ∑ s' : Fin m → Bool, ∑ r0 : Fin B, ∑ b0 : Bool, term r0 b0 s' := by
      have h1 : ∀ r0 : Fin B,
          (∑ b0 : Bool, ∑ s' : Fin m → Bool, term r0 b0 s') =
          ∑ s' : Fin m → Bool, ∑ b0 : Bool, term r0 b0 s' := fun _ => Finset.sum_comm
      simp_rw [h1]
      exact Finset.sum_comm
    change (∑ r0 : Fin B, ∑ b0 : Bool, ∑ s' : Fin m → Bool, term r0 b0 s') = _
    rw [hswap1]
    refine Finset.sum_congr rfl fun s' _ => ?_
    let S : Fin B → ℝ := fun r => ∑ j : Fin m, if h' j = r then boolSign (s' j) else 0
    have hstep : ∀ (r0 : Fin B) (b0 : Bool),
        ∑ r : Fin B,
          (∑ j : Fin (m + 1),
            if (Fin.cons r0 h' : Fin (m + 1) → Fin B) j = r then
              boolSign ((Fin.cons b0 s' : Fin (m + 1) → Bool) j) else 0) ^ 2 =
        (∑ r : Fin B, S r ^ 2) + 1 + 2 * boolSign b0 * S r0 := by
      intro r0 b0
      have hterm : ∀ r : Fin B,
          (∑ j : Fin (m + 1),
            if (Fin.cons r0 h' : Fin (m + 1) → Fin B) j = r then
              boolSign ((Fin.cons b0 s' : Fin (m + 1) → Bool) j) else 0) ^ 2 =
          S r ^ 2 + if r0 = r then 1 + 2 * boolSign b0 * S r else 0 := by
        intro r
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have hb2 : boolSign b0 ^ 2 = 1 := by cases b0 <;> simp [boolSign]
        by_cases hr : r0 = r
        · simp only [hr, ↓reduceIte]
          change (boolSign b0 + S r) ^ 2 = S r ^ 2 + (1 + 2 * boolSign b0 * S r)
          nlinarith [hb2]
        · simp only [hr, ↓reduceIte, zero_add, add_zero]; rfl
      simp_rw [hterm, Finset.sum_add_distrib]
      have hdelta : ∑ r : Fin B, (if r0 = r then 1 + 2 * boolSign b0 * S r else 0) =
          1 + 2 * boolSign b0 * S r0 := by
        rw [Finset.sum_eq_single r0]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      rw [hdelta]; ring
    have hinner : ∀ r0 : Fin B,
        (∑ b0 : Bool, term r0 b0 s') =
        Real.exp (α * ∑ r : Fin B, S r ^ 2) * (2 * Real.exp α * Real.cosh (2 * α * S r0)) := by
      intro r0
      dsimp only [term]
      simp_rw [hstep r0]
      rw [Fintype.sum_bool]
      simp only [boolSign, ↓reduceIte, Bool.false_eq_true, Real.cosh_eq]
      have h1 : Real.exp (α * ((∑ r : Fin B, S r ^ 2) + 1 + 2 * 1 * S r0)) =
          Real.exp (α * ∑ r : Fin B, S r ^ 2) * Real.exp α * Real.exp (2 * α * S r0) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (α * ((∑ r : Fin B, S r ^ 2) + 1 + 2 * -1 * S r0)) =
          Real.exp (α * ∑ r : Fin B, S r ^ 2) * Real.exp α * Real.exp (-(2 * α * S r0)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [h1, h2]; ring
    simp_rw [hinner, ← Finset.mul_sum]
    dsimp only [S]
  -- Wait: rewrite cleanly without swapping `r0` twice!
  -- Actually let's bound the inner sum `∑ r0, cosh(2α S r0)` directly!
  have hcosh_sum : ∀ (h' : Fin m → Fin B) (s' : Fin m → Bool),
      ∑ r0 : Fin B, Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0)) ≤
        (B : ℝ) * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ)) := by
    intro h' s'
    let n : Fin B → ℝ := fun r => ∑ j : Fin m, if h' j = r then (1 : ℝ) else 0
    have hn_nn : ∀ r : Fin B, 0 ≤ n r := fun r =>
      Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
    have hn_sum : ∑ r : Fin B, n r = (m : ℝ) := by
      dsimp [n]
      rw [Finset.sum_comm]
      have h1 : ∀ j : Fin m, ∑ r : Fin B, (if h' j = r then (1 : ℝ) else 0) = 1 := fun j => by
        rw [Finset.sum_eq_single (h' j)]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hS_le_n : ∀ r : Fin B, |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0| ≤ n r := by
      intro r
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hj : h' j = r
      · simp only [hj, ↓reduceIte]
        cases s' j <;> simp [boolSign]
      · simp [hj]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, Real.cosh_zero, sub_self,
        zero_div, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one, Nat.cast_zero, le_refl]
    · rcases eq_or_lt_of_le hα with rfl | hαpos
      · simp only [mul_zero, zero_mul, Real.cosh_zero, sub_self, zero_div, add_zero,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, le_refl]
      · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hMpos : 0 < 2 * α * (m : ℝ) := by positivity
        have hterm : ∀ r : Fin B,
            Real.cosh (2 * α * (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0)) ≤
              1 + (n r / (m : ℝ)) * (Real.cosh (2 * α * (m : ℝ)) - 1) := by
          intro r
          have heven : Real.cosh (2 * α * (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0)) =
              Real.cosh (2 * α * |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0|) := by
            set v := ∑ j : Fin m, if h' j = r then boolSign (s' j) else 0
            rcases le_total 0 v with hv | hv
            · rw [abs_of_nonneg hv]
            · rw [abs_of_nonpos hv, show 2 * α * -v = -(2 * α * v) by ring, Real.cosh_neg]
          rw [heven]
          have hnr_le_m : n r ≤ (m : ℝ) := by
            rw [← hn_sum]
            exact Finset.single_le_sum (fun r' _ => hn_nn r') (Finset.mem_univ r)
          have h1 : Real.cosh (2 * α * |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0|) - 1 ≤
              ((2 * α * |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0|) / (2 * α * (m : ℝ))) *
                (Real.cosh (2 * α * (m : ℝ)) - 1) :=
            cosh_sub_one_le_linear hMpos (by positivity)
              (mul_le_mul_of_nonneg_left ((hS_le_n r).trans hnr_le_m) (by linarith))
          have h2 : (2 * α * |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0|) /
                (2 * α * (m : ℝ)) ≤ n r / (m : ℝ) := by
            have hcancel : (2 * α * |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0|) /
                (2 * α * (m : ℝ)) =
                |∑ j : Fin m, if h' j = r then boolSign (s' j) else 0| / (m : ℝ) :=
              mul_div_mul_left _ _ (by positivity)
            rw [hcancel]
            exact div_le_div_of_nonneg_right (hS_le_n r) hmpos.le
          have hcosh_nn : 0 ≤ Real.cosh (2 * α * (m : ℝ)) - 1 := by
            linarith [one_le_cosh_real (2 * α * (m : ℝ))]
          have h3 := mul_le_mul_of_nonneg_right h2 hcosh_nn
          linarith
        calc ∑ r : Fin B, Real.cosh (2 * α * (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0))
            ≤ ∑ r : Fin B, (1 + (n r / (m : ℝ)) * (Real.cosh (2 * α * (m : ℝ)) - 1)) :=
              Finset.sum_le_sum fun r _ => hterm r
          _ = (B : ℝ) + ((∑ r : Fin B, n r) / (m : ℝ)) * (Real.cosh (2 * α * (m : ℝ)) - 1) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.sum_div]
          _ = (B : ℝ) * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ)) := by
              rw [hn_sum, div_self hmpos.ne', one_mul]; field_simp [hBpos.ne']
  -- Combine `hsplit_sum` and `hcosh_sum`!
  -- First note `hsplit_sum` had an unnecessary `Finset.sum_comm` on line 760 — fix cleanly via calc:
  rw [hsplit_sum]
  have hbound_sum :
      (∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
        Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) *
        (2 * Real.exp α * ∑ r0 : Fin B,
          Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0)))) ≤
      (2 * (B : ℝ) * Real.exp α * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ))) *
        (∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
          Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s' _ => ?_
    have hc := hcosh_sum h' s'
    have hexp_nn : 0 ≤ Real.exp (α * ∑ r : Fin B,
        (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) := (Real.exp_pos _).le
    have h1 : 2 * Real.exp α * ∑ r0 : Fin B,
        Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0)) ≤
        2 * Real.exp α * ((B : ℝ) * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ))) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    calc Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) *
          (2 * Real.exp α * ∑ r0 : Fin B,
            Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0)))
        ≤ Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) *
          (2 * Real.exp α * ((B : ℝ) * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ)))) :=
          mul_le_mul_of_nonneg_left h1 hexp_nn
      _ = _ := by ring
  calc (1 / (2 * (B : ℝ)) ^ (m + 1)) *
        (∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
          Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2) *
          (2 * Real.exp α * ∑ r0 : Fin B,
            Real.cosh (2 * α * (∑ j : Fin m, if h' j = r0 then boolSign (s' j) else 0))))
      ≤ (1 / (2 * (B : ℝ)) ^ (m + 1)) *
        ((2 * (B : ℝ) * Real.exp α * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ))) *
          (∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
            Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2))) :=
        mul_le_mul_of_nonneg_left hbound_sum (by positivity)
    _ = Real.exp α * (1 + (Real.cosh (2 * α * (m : ℝ)) - 1) / (B : ℝ)) *
          ((1 / (2 * (B : ℝ)) ^ m) *
            ∑ h' : Fin m → Fin B, ∑ s' : Fin m → Bool,
              Real.exp (α * ∑ r : Fin B, (∑ j : Fin m, if h' j = r then boolSign (s' j) else 0) ^ 2)) := by
        rw [pow_succ]; field_simp [hBpos.ne']

/-- Iterated induction bound: for all `0 < B`, `m : ℕ`, `α ≥ 0`:
`knFinMGF B m α ≤ exp(m * α) * ∏ j ∈ range m, (1 + (cosh(2αj) - 1) / B)`. -/
theorem knFinMGF_le_prod {B : ℕ} (hB : 0 < B) (m : ℕ) {α : ℝ} (hα : 0 ≤ α) :
    knFinMGF B m α ≤
      Real.exp ((m : ℝ) * α) *
        ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / (B : ℝ)) := by
  induction m with
  | zero =>
    have h0 : knFinMGF B 0 α = 1 := by
      unfold knFinMGF
      simp
    rw [h0]
    simp
  | succ k ih =>
    have hstep := knFinMGF_succ_le hB k hα
    have hfac_nn : 0 ≤ Real.exp α * (1 + (Real.cosh (2 * α * (k : ℝ)) - 1) / (B : ℝ)) := by
      have hc : 0 ≤ Real.cosh (2 * α * (k : ℝ)) - 1 := by linarith [one_le_cosh_real (2 * α * (k : ℝ))]
      positivity
    calc knFinMGF B (k + 1) α
        ≤ Real.exp α * (1 + (Real.cosh (2 * α * (k : ℝ)) - 1) / (B : ℝ)) * knFinMGF B k α := hstep
      _ ≤ Real.exp α * (1 + (Real.cosh (2 * α * (k : ℝ)) - 1) / (B : ℝ)) *
            (Real.exp ((k : ℝ) * α) *
              ∏ j ∈ Finset.range k, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / (B : ℝ))) :=
          mul_le_mul_of_nonneg_left ih hfac_nn
      _ = Real.exp (((k + 1 : ℕ) : ℝ) * α) *
            ∏ j ∈ Finset.range (k + 1), (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / (B : ℝ)) := by
          rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one]
          have hexp : Real.exp α * Real.exp ((k : ℝ) * α) = Real.exp (((k : ℝ) + 1) * α) := by
            rw [← Real.exp_add]; congr 1; ring
          calc Real.exp α * (1 + (Real.cosh (2 * α * (k : ℝ)) - 1) / (B : ℝ)) *
                (Real.exp ((k : ℝ) * α) *
                  ∏ j ∈ Finset.range k, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / (B : ℝ)))
              = (Real.exp α * Real.exp ((k : ℝ) * α)) *
                ((∏ j ∈ Finset.range k, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / (B : ℝ))) *
                  (1 + (Real.cosh (2 * α * (k : ℝ)) - 1) / (B : ℝ))) := by ring
            _ = _ := by rw [hexp]

/-- Geometric-series bound on the heavy product for all `1 ≤ k ≤ 8` at `B = 32, θ = 2`:
`exp 2 * ∏ j ∈ range (k + 1), (1 + (cosh(4j / k) - 1) / 32) ≤ (29/25)^32`. -/
theorem heavy_prod_bound_32 {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8) :
    Real.exp 2 *
      ∏ j ∈ Finset.range (k + 1), (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) ≤
      (29 / 25 : ℝ) ^ 32 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk8R : (k : ℝ) ≤ 8 := by exact_mod_cast hk8
  rw [Finset.prod_range_succ]
  have hlast_arg : 4 * (k : ℝ) / (k : ℝ) = 4 := mul_div_cancel_right₀ 4 hkpos.ne'
  rw [hlast_arg]
  -- Bound `∏_{j < k} (1 + (cosh(4j/k) - 1)/32) ≤ exp(∑_{j < k} (cosh(4j/k) - 1)/32)`.
  have hprod_le_exp :
      ∏ j ∈ Finset.range k, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) ≤
        Real.exp (∑ j ∈ Finset.range k, (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod (fun j _ => by
      have : 0 ≤ Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1 := by linarith [one_le_cosh_real (4 * (j : ℝ) / (k : ℝ))]
      positivity) fun j _ => by
        linarith [Real.add_one_le_exp ((Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32)]
  -- Bound `∑_{j < k} (cosh(4j/k) - 1) / 32 ≤ 25 / 16` via geometric series.
  have hsum_le : ∑ j ∈ Finset.range k, (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32 ≤ 25 / 16 := by
    -- `cosh u - 1 ≤ (exp u - 1) / 2` for `u ≥ 0`.
    have h1 : ∀ j ∈ Finset.range k,
        (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32 ≤
          (Real.exp (4 / (k : ℝ)) ^ j - 1) / 64 := by
      intro j _
      have hu : 0 ≤ 4 * (j : ℝ) / (k : ℝ) := by positivity
      have hneg : Real.exp (-(4 * (j : ℝ) / (k : ℝ))) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpow : Real.exp (4 / (k : ℝ)) ^ j = Real.exp (4 * (j : ℝ) / (k : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, Real.cosh_eq]
      linarith
    have hgeom : ∑ j ∈ Finset.range k, Real.exp (4 / (k : ℝ)) ^ j =
        (Real.exp (4 : ℝ) - 1) / (Real.exp (4 / (k : ℝ)) - 1) := by
      have hne : Real.exp (4 / (k : ℝ)) ≠ 1 := by
        have hgt : (1 : ℝ) < Real.exp (4 / (k : ℝ)) := by
          rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by positivity)
        exact hgt.ne'
      rw [geom_sum_eq hne]
      have hpowk : Real.exp (4 / (k : ℝ)) ^ k = Real.exp (4 : ℝ) := by
        rw [← Real.exp_nat_mul, mul_div_cancel₀ 4 hkpos.ne']
      rw [hpowk]
    have hden : 4 / (k : ℝ) ≤ Real.exp (4 / (k : ℝ)) - 1 := by
      linarith [Real.add_one_le_exp (4 / (k : ℝ))]
    have hexp4_lt : Real.exp (4 : ℝ) < 55 := by
      have h4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc Real.exp 1 ^ 4 ≤ (2.718282 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 4
        _ < 55 := by norm_num
    have hexp4_gt1 : (1 : ℝ) ≤ Real.exp (4 : ℝ) := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
    have hgeom_le : (Real.exp (4 : ℝ) - 1) / (Real.exp (4 / (k : ℝ)) - 1) ≤
        (54 : ℝ) * (k : ℝ) / 4 := by
      calc (Real.exp (4 : ℝ) - 1) / (Real.exp (4 / (k : ℝ)) - 1)
          ≤ (Real.exp (4 : ℝ) - 1) / (4 / (k : ℝ)) :=
            div_le_div_of_nonneg_left (by linarith) (by positivity) hden
        _ = (Real.exp (4 : ℝ) - 1) * (k : ℝ) / 4 := by field_simp [hkpos.ne']
        _ ≤ 54 * (k : ℝ) / 4 := by nlinarith
    calc ∑ j ∈ Finset.range k, (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32
        ≤ ∑ j ∈ Finset.range k, (Real.exp (4 / (k : ℝ)) ^ j - 1) / 64 := Finset.sum_le_sum h1
      _ = ((∑ j ∈ Finset.range k, Real.exp (4 / (k : ℝ)) ^ j) - (k : ℝ)) / 64 := by
          rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, mul_one]
      _ ≤ (54 * (k : ℝ) / 4 - (k : ℝ)) / 64 := by rw [hgeom]; linarith
      _ = 50 * (k : ℝ) / 256 := by ring
      _ ≤ 50 * 8 / 256 := by linarith
      _ = 25 / 16 := by norm_num
  -- Numerical bounds: `exp 2 ≤ 74/10`, `exp(25/16) ≤ 5`, `1 + (cosh 4 - 1)/32 ≤ 119/64`.
  have hexp2 : Real.exp (2 : ℝ) ≤ 74 / 10 := by
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]
    calc Real.exp 1 ^ 2 ≤ (2.718282 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 2
      _ ≤ 74 / 10 := by norm_num
  have hexp2516 : Real.exp (25 / 16 : ℝ) ≤ 5 := by
    have hpow : Real.exp (25 / 16 : ℝ) ^ 16 ≤ (5 : ℝ) ^ 16 := by
      have he16 : Real.exp (25 / 16 : ℝ) ^ 16 = Real.exp (25 : ℝ) := by
        rw [← Real.exp_nat_mul]; norm_num
      have he25 : Real.exp (25 : ℝ) = Real.exp 1 ^ 25 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [he16, he25]
      calc Real.exp 1 ^ 25 ≤ (2.718282 : ℝ) ^ 25 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 25
        _ ≤ (5 : ℝ) ^ 16 := by norm_num
    by_contra hlt
    push Not at hlt
    have hgt : (5 : ℝ) ^ 16 < Real.exp (25 / 16 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    linarith
  have hcosh4_fac : 1 + (Real.cosh (4 : ℝ) - 1) / 32 ≤ 119 / 64 := by
    have hexp4_lt : Real.exp (4 : ℝ) < 55 := by
      have h4 : Real.exp (4 : ℝ) = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc Real.exp 1 ^ 4 ≤ (2.718282 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_2718282.le 4
        _ < 55 := by norm_num
    have hneg : Real.exp (-(4 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [Real.cosh_eq]
    linarith
  have hfac_nn : 0 ≤ 1 + (Real.cosh (4 : ℝ) - 1) / 32 := by
    linarith [one_le_cosh_real 4]
  have hprod_le5 : ∏ j ∈ Finset.range k, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) ≤ 5 :=
    hprod_le_exp.trans ((Real.exp_le_exp.mpr hsum_le).trans hexp2516)
  have hprod_nn : 0 ≤ ∏ j ∈ Finset.range k, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) :=
    Finset.prod_nonneg fun j _ => by
      have : 0 ≤ Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1 := by linarith [one_le_cosh_real (4 * (j : ℝ) / (k : ℝ))]
      positivity
  calc Real.exp 2 *
        ((∏ j ∈ Finset.range k, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32)) *
          (1 + (Real.cosh (4 : ℝ) - 1) / 32))
      ≤ (74 / 10 : ℝ) * (5 * (119 / 64)) :=
        mul_le_mul hexp2 (mul_le_mul hprod_le5 hcosh4_fac hfac_nn (by norm_num))
          (mul_nonneg hprod_nn hfac_nn) (by norm_num)
    _ ≤ (29 / 25 : ℝ) ^ 32 := by norm_num

/-- **Heavy regime (`1/9 < t ≤ 1`):** rescaled 2-term AM–GM + 4-line martingale induction at
`B = 32, θ = 2`:
`∫⁻ g, ofReal(((1/32) ∑ r, cosh(√(4t) g r))^(1/t)) ∂(stdGaussPi 32) ≤ ofReal((29/25)^32)`. -/
theorem heavy_regime_bound_32 {t : ℝ} (ht9 : 1 / 9 < t) (ht1 : t ≤ 1) :
    ∫⁻ g : Fin 32 → ℝ,
        ENNReal.ofReal (((1 / (32 : ℝ)) * ∑ r : Fin 32,
          Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)) ∂(stdGaussPi 32) ≤
      ENNReal.ofReal ((29 / 25 : ℝ) ^ 32) := by
  have ht0 : 0 < t := by linarith
  set p : ℝ := 1 / t
  have hp1 : 1 ≤ p := (one_le_div ht0).mpr ht1
  have hp9 : p < 9 := (div_lt_iff₀ ht0).mpr (by linarith)
  set k : ℕ := Nat.floor p
  have hk1 : 1 ≤ k := Nat.le_floor (by simpa using hp1)
  have hk8 : k ≤ 8 := by
    have hklt : k < 9 := (Nat.floor_lt (by linarith)).mpr hp9
    omega
  have hk_le_p : (k : ℝ) ≤ p := Nat.floor_le (by linarith)
  have hp_lt_k1 : p < (k : ℝ) + 1 := Nat.lt_floor_add_one p
  set lam : ℝ := p - (k : ℝ)
  have hlam0 : 0 ≤ lam := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  have h1m_nn : 0 ≤ 1 - lam := by linarith
  have hsum_lam : (1 - lam) + lam = 1 := by ring
  set α : ℝ := 2 * t
  have hα0 : 0 ≤ α := by positivity
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_le : α ≤ 2 / (k : ℝ) := by
    have ht_le : t ≤ 1 / (k : ℝ) := by
      have hkt : (k : ℝ) * t ≤ 1 := (le_div_iff₀ ht0).mp hk_le_p
      rw [le_div_iff₀ hkpos]; linarith
    have hmul : 2 * t ≤ 2 * (1 / (k : ℝ)) := by linarith
    have h2 : 2 * (1 / (k : ℝ)) = 2 / (k : ℝ) := by ring
    dsimp [α]; linarith
  -- Pointwise rescaled 2-term AM–GM:
  -- `F(g)^p = exp 2 * (exp(-k α) F(g)^k)^(1-lam) * (exp(-(k+1) α) F(g)^(k+1))^lam`
  -- `       ≤ (1-lam) * (exp 2 * exp(-k α) * F(g)^k) + lam * (exp 2 * exp(-(k+1) α) * F(g)^(k+1))`.
  let F : (Fin 32 → ℝ) → ℝ := fun g =>
    (1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * α) * g r)
  have hF_pos : ∀ g : Fin 32 → ℝ, 0 < F g := fun g =>
    mul_pos (by norm_num) (Finset.sum_pos (fun r _ => Real.cosh_pos _) Finset.univ_nonempty)
  have hpt : ∀ g : Fin 32 → ℝ,
      ENNReal.ofReal (((1 / (32 : ℝ)) * ∑ r : Fin 32,
          Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)) ≤
        ENNReal.ofReal ((1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α))) *
          ENNReal.ofReal (F g ^ k) +
        ENNReal.ofReal (lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α))) *
          ENNReal.ofReal (F g ^ (k + 1)) := by
    intro g
    have hFeq : (1 / (32 : ℝ)) * ∑ r : Fin 32, Real.cosh (Real.sqrt (2 * 2 * t) * g r) = F g := by
      dsimp [F, α]
      have harg : 2 * 2 * t = 2 * (2 * t) := by ring
      rw [harg]
    rw [hFeq]
    have hFg := hF_pos g
    have hA_nn : 0 ≤ Real.exp (-((k : ℝ) * α)) * F g ^ k := by positivity
    have hB_nn : 0 ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) * α)) * F g ^ (k + 1) := by positivity
    have hexp_ident : F g ^ p =
        Real.exp 2 *
          ((Real.exp (-((k : ℝ) * α)) * F g ^ k) ^ (1 - lam) *
           (Real.exp (-(((k + 1 : ℕ) : ℝ) * α)) * F g ^ (k + 1)) ^ lam) := by
      rw [Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hFg.le k),
        Real.mul_rpow (Real.exp_pos _).le (pow_nonneg hFg.le (k + 1)),
        ← Real.exp_mul, ← Real.exp_mul, ← Real.rpow_natCast (F g) k,
        ← Real.rpow_natCast (F g) (k + 1), ← Real.rpow_mul hFg.le, ← Real.rpow_mul hFg.le]
      have hprod_exp :
          Real.exp 2 *
            (Real.exp (-((k : ℝ) * α) * (1 - lam)) * Real.exp (-(((k + 1 : ℕ) : ℝ) * α) * lam)) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        have hzero : 2 + (-((k : ℝ) * α) * (1 - lam) + -(((k + 1 : ℕ) : ℝ) * α) * lam) = 0 := by
          have hpt_eq : p * t = 1 := div_mul_cancel₀ 1 ht0.ne'
          push_cast
          dsimp [lam, α]
          linarith
        rw [hzero, Real.exp_zero]
      have hprod_F : F g ^ ((k : ℝ) * (1 - lam)) * F g ^ (((k + 1 : ℕ) : ℝ) * lam) = F g ^ p := by
        rw [← Real.rpow_add hFg]
        congr 1; push_cast; dsimp [lam]; ring
      calc F g ^ p = 1 * F g ^ p := (one_mul _).symm
        _ = (Real.exp 2 *
              (Real.exp (-((k : ℝ) * α) * (1 - lam)) *
                Real.exp (-(((k + 1 : ℕ) : ℝ) * α) * lam))) *
            (F g ^ ((k : ℝ) * (1 - lam)) * F g ^ (((k + 1 : ℕ) : ℝ) * lam)) := by
            rw [hprod_exp, hprod_F]
        _ = _ := by ring
    have hamgm := Real.geom_mean_le_arith_mean2_weighted h1m_nn hlam0 hA_nn hB_nn hsum_lam
    have hle_real : F g ^ p ≤
        (1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α)) * F g ^ k +
        lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α)) * F g ^ (k + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hamgm (Real.exp_pos 2).le
      rw [← hexp_ident] at h1
      linarith
    calc ENNReal.ofReal (F g ^ p)
        ≤ ENNReal.ofReal ((1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α)) * F g ^ k +
            lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α)) * F g ^ (k + 1)) :=
          ENNReal.ofReal_le_ofReal hle_real
      _ = ENNReal.ofReal ((1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α))) *
            ENNReal.ofReal (F g ^ k) +
          ENNReal.ofReal (lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α))) *
            ENNReal.ofReal (F g ^ (k + 1)) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          · exact ENNReal.ofReal_mul (by positivity)
          · exact ENNReal.ofReal_mul (by positivity)
  -- Bound the two shifted combinatorial MGFs by `(29/25)^32`.
  have hshift_le : ∀ m : ℕ, m ≤ k + 1 →
      Real.exp 2 * Real.exp (-((m : ℝ) * α)) * knFinMGF 32 m α ≤ (29 / 25 : ℝ) ^ 32 := by
    intro m hmk1
    have hprod_m := knFinMGF_le_prod (B := 32) (by norm_num) m hα0
    have hcancel : Real.exp (-((m : ℝ) * α)) * Real.exp ((m : ℝ) * α) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hfac_le : ∀ j ∈ Finset.range m,
        1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32 ≤
          1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32 := by
      intro j _
      have harg : 2 * α * (j : ℝ) ≤ 4 * (j : ℝ) / (k : ℝ) := by
        have h1 : 2 * α ≤ 4 / (k : ℝ) := by
          have h2 : 2 * (2 / (k : ℝ)) = 4 / (k : ℝ) := by ring
          linarith
        calc 2 * α * (j : ℝ) ≤ (4 / (k : ℝ)) * (j : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg j)
          _ = 4 * (j : ℝ) / (k : ℝ) := by ring
      have hcosh_mono : Real.cosh (2 * α * (j : ℝ)) ≤ Real.cosh (4 * (j : ℝ) / (k : ℝ)) := by
        have hmono : MonotoneOn Real.cosh (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
            (fun x _ => (Real.hasDerivAt_cosh x).differentiableAt.differentiableWithinAt)
            (fun x hx => by
              rw [interior_Ici] at hx
              rw [(Real.hasDerivAt_cosh x).deriv]
              exact sinh_nonneg_of_nonneg hx.le)
        exact hmono (show 0 ≤ 2 * α * (j : ℝ) by positivity)
          (show 0 ≤ 4 * (j : ℝ) / (k : ℝ) by positivity) harg
      linarith
    have hprod_range_mono : ∀ n : ℕ, m ≤ n →
        ∏ j ∈ Finset.range m, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) ≤
        ∏ j ∈ Finset.range n, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) := by
      intro n hmn
      induction n, hmn using Nat.le_induction with
      | base => exact le_rfl
      | succ n' _ ih =>
        rw [Finset.prod_range_succ]
        have hge1 : 1 ≤ 1 + (Real.cosh (4 * (n' : ℝ) / (k : ℝ)) - 1) / 32 := by
          linarith [one_le_cosh_real (4 * (n' : ℝ) / (k : ℝ))]
        have hnn : 0 ≤ ∏ j ∈ Finset.range n', (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) :=
          Finset.prod_nonneg fun j _ => by linarith [one_le_cosh_real (4 * (j : ℝ) / (k : ℝ))]
        exact ih.trans (le_mul_of_one_le_right hnn hge1)
    have hprod_sub :
        ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32) ≤
        ∏ j ∈ Finset.range (k + 1), (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) := by
      calc ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32)
          ≤ ∏ j ∈ Finset.range m, (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) :=
            Finset.prod_le_prod (fun j _ => by
              have : 0 ≤ Real.cosh (2 * α * (j : ℝ)) - 1 := by linarith [one_le_cosh_real (2 * α * (j : ℝ))]
              positivity) hfac_le
        _ ≤ ∏ j ∈ Finset.range (k + 1), (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) :=
            hprod_range_mono (k + 1) hmk1
    calc Real.exp 2 * Real.exp (-((m : ℝ) * α)) * knFinMGF 32 m α
        ≤ Real.exp 2 * Real.exp (-((m : ℝ) * α)) *
            (Real.exp ((m : ℝ) * α) *
              ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32)) :=
          mul_le_mul_of_nonneg_left hprod_m (by positivity)
      _ = Real.exp 2 * ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32) := by
          calc Real.exp 2 * Real.exp (-((m : ℝ) * α)) *
                (Real.exp ((m : ℝ) * α) *
                  ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32))
              = Real.exp 2 * (Real.exp (-((m : ℝ) * α)) * Real.exp ((m : ℝ) * α)) *
                ∏ j ∈ Finset.range m, (1 + (Real.cosh (2 * α * (j : ℝ)) - 1) / 32) := by ring
            _ = _ := by rw [hcancel, mul_one]
      _ ≤ Real.exp 2 *
            ∏ j ∈ Finset.range (k + 1), (1 + (Real.cosh (4 * (j : ℝ) / (k : ℝ)) - 1) / 32) :=
          mul_le_mul_of_nonneg_left hprod_sub (Real.exp_pos 2).le
      _ ≤ (29 / 25 : ℝ) ^ 32 := heavy_prod_bound_32 hk1 hk8
  -- Integrate the pointwise AM–GM bound over `stdGaussPi 32`.
  have hmeasF : ∀ n : ℕ, Measurable (fun g : Fin 32 → ℝ => ENNReal.ofReal (F g ^ n)) := fun n =>
    ENNReal.measurable_ofReal.comp ((Measurable.pow_const
      (measurable_const.mul (Finset.measurable_sum _ fun r _ =>
        Real.continuous_cosh.measurable.comp (measurable_const.mul (measurable_pi_apply r)))) n))
  calc ∫⁻ g : Fin 32 → ℝ,
          ENNReal.ofReal (((1 / (32 : ℝ)) * ∑ r : Fin 32,
            Real.cosh (Real.sqrt (2 * 2 * t) * g r)) ^ (1 / t)) ∂(stdGaussPi 32)
      ≤ ∫⁻ g : Fin 32 → ℝ,
          (ENNReal.ofReal ((1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α))) *
            ENNReal.ofReal (F g ^ k) +
           ENNReal.ofReal (lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α))) *
            ENNReal.ofReal (F g ^ (k + 1))) ∂(stdGaussPi 32) := lintegral_mono hpt
    _ = ENNReal.ofReal ((1 - lam) * Real.exp 2 * Real.exp (-((k : ℝ) * α))) *
          (∫⁻ g : Fin 32 → ℝ, ENNReal.ofReal (F g ^ k) ∂(stdGaussPi 32)) +
        ENNReal.ofReal (lam * Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α))) *
          (∫⁻ g : Fin 32 → ℝ, ENNReal.ofReal (F g ^ (k + 1)) ∂(stdGaussPi 32)) := by
        rw [lintegral_add_left (measurable_const.mul (hmeasF k)),
          lintegral_const_mul _ (hmeasF k), lintegral_const_mul _ (hmeasF (k + 1))]
    _ = ENNReal.ofReal ((1 - lam) * (Real.exp 2 * Real.exp (-((k : ℝ) * α)) * knFinMGF 32 k α) +
          lam * (Real.exp 2 * Real.exp (-(((k + 1 : ℕ) : ℝ) * α)) * knFinMGF 32 (k + 1) α)) := by
        have hFk : ∫⁻ g : Fin 32 → ℝ, ENNReal.ofReal (F g ^ k) ∂(stdGaussPi 32) =
            ENNReal.ofReal (knFinMGF 32 k α) := by
          simpa [F] using lintegral_cosh_pow_eq_knFinMGF (B := 32) (by norm_num) k hα0
        have hFk1 : ∫⁻ g : Fin 32 → ℝ, ENNReal.ofReal (F g ^ (k + 1)) ∂(stdGaussPi 32) =
            ENNReal.ofReal (knFinMGF 32 (k + 1) α) := by
          simpa [F] using lintegral_cosh_pow_eq_knFinMGF (B := 32) (by norm_num) (k + 1) hα0
        rw [hFk, hFk1]
        have hkn_nn : ∀ n, 0 ≤ knFinMGF 32 n α := fun n => by
          unfold knFinMGF
          exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg (by positivity) (hkn_nn k))
            (mul_nonneg (by positivity) (hkn_nn (k + 1)))]
        congr 1; ring
    _ ≤ ENNReal.ofReal ((29 / 25 : ℝ) ^ 32) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := hshift_le k (Nat.le_succ k)
        have h2 := hshift_le (k + 1) le_rfl
        have hm1 := mul_le_mul_of_nonneg_left h1 h1m_nn
        have hm2 := mul_le_mul_of_nonneg_left h2 hlam0
        linarith

/-! ### 5. Single-block MGF bound & 128-bit Kane–Nelson upper tail / two-sided theorem -/

/-- **Uniform single-block exponential MGF bound (`B = 32, θ = 2`):**
For **every** dimension `m` and **every** unit vector `u : Fin m → ℝ` (`∑ u_j² = 1`),
`exp(2 * Y_b(u))` is integrable and `∫ ω, exp(2 * Y_b(u)(ω)) ∂μ ≤ (29/25)^32`. -/
theorem IsKNBlock.exp_two_energy_integrable_and_le_32 {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin m → Ω → Fin 32} {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (u : Fin m → ℝ) (hu : ∑ j : Fin m, u j ^ 2 = 1) :
    Integrable (fun ω => Real.exp (2 * knBlockEnergy h σ u ω)) μ ∧
      ∫ ω, Real.exp (2 * knBlockEnergy h σ u ω) ∂μ ≤ (29 / 25 : ℝ) ^ 32 := by
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * knBlockEnergy h σ u ω)) ∂μ ≤
      ENNReal.ofReal ((29 / 25 : ℝ) ^ 32) := by
    refine knBlock_mgf_le_sup_equal_weight hB u hu (by norm_num) (by positivity) ?_
    intro t ht0 ht1
    by_cases ht9 : t ≤ 1 / 9
    · exact light_regime_bound_32 ht0 ht9
    · push Not at ht9
      exact heavy_regime_bound_32 ht9 ht1
  have hmeas : Measurable (fun ω => Real.exp (2 * knBlockEnergy h σ u ω)) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    unfold knBlockEnergy
    exact Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun j _ =>
      (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
        ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable)).pow_const 2
  have hint : Integrable (fun ω => Real.exp (2 * knBlockEnergy h σ u ω)) μ := by
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hof := ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [← hof] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint

/-- Full integer ℓ₂ norm `‖J w‖₂ = √(∑ b, knBlockEnergy (h b) (σ b) w)` of an `s`-block
Kane–Nelson matrix (without mod-`q` reduction). -/
noncomputable def knMatrixL2Norm {Ω : Type*} {s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω)

/-- Parametric Chernoff upper tail for `s = 32, B = 32` (`n = 1024`): for any `w : Fin m → ℤ`
with `w ≠ 0` and any `C > 0`:
`Pr[C * ‖w‖₂² ≤ ∑ b, Y_b(w)] ≤ exp(-2 * C) * (29 / 25) ^ 1024`. -/
theorem IsKNMatrix.upper_tail_32x32_gen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) (hw : w ≠ 0) {C : ℝ} (_hC : 0 ≤ C) :
    μ.real {ω | C * sqNorm w ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω} ≤
      Real.exp (-(2 * C)) * (29 / 25 : ℝ) ^ 1024 := by
  have hsq_pos : 0 < sqNorm w := by
    have hne : ∃ j : Fin m, w j ≠ 0 := by
      by_contra hall; push Not at hall; exact hw (funext hall)
    obtain ⟨j0, hj0⟩ := hne
    have hj0_pos : (0 : ℝ) < (w j0 : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj0)
    have hle := Finset.single_le_sum (f := fun j : Fin m => (w j : ℝ) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j0)
    exact lt_of_lt_of_le hj0_pos hle
  have hnorm_pos : 0 < l2Norm w := by
    rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  have hscale : ∀ b : Fin 32, ∀ ω : Ω,
      knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω =
        sqNorm w * knBlockEnergy (h b) (σ b) u ω := by
    intro b ω
    unfold knBlockEnergy knBlockCoordR
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsum : (∑ j : Fin m, if h b j ω = r then (σ b j ω : ℝ) * (w j : ℝ) else 0) =
        l2Norm w * ∑ j : Fin m, if h b j ω = r then (σ b j ω : ℝ) * u j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · dsimp [u]; field_simp [hnorm_pos.ne']
      · ring
    rw [hsum, mul_pow, l2Norm_sq]
  have hsub : {ω | C * sqNorm w ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω} ⊆
      {ω | Real.exp (2 * C) ≤ ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)} := by
    intro ω hω
    change Real.exp (2 * C) ≤ _
    rw [← Real.exp_sum, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have h1 : C * sqNorm w ≤ sqNorm w * ∑ b : Fin 32, knBlockEnergy (h b) (σ b) u ω := by
      simpa [hscale, ← Finset.mul_sum] using hω
    have h2 : C ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) u ω := by
      nlinarith [hsq_pos]
    linarith
  have hblock := fun b : Fin 32 => (hM.block b).exp_two_energy_integrable_and_le_32 u hu
  have hmeas_b : ∀ b : Fin 32, Measurable (fun ω => Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)) := by
    intro b
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    unfold knBlockEnergy
    exact Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun j _ =>
      (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
        (((hM.block b).hash_unif j).measurable.prodMk ((hM.block b).sign_rad j).measurable)).pow_const 2
  have hindep_exp : iIndepFun (fun b : Fin 32 => fun ω => Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)) μ :=
    (hM.iIndepFun_energy u).comp (fun _ x => Real.exp (2 * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  -- Product of a.e.-bounded measurable random variables is integrable on a probability space.
  have hint_prod : Integrable (fun ω => ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)) μ := by
    let U : ℝ := ∑ j : Fin m, |u j|
    let C_blk : ℝ := Real.exp (2 * (32 * U ^ 2))
    refine Integrable.of_bound (Finset.measurable_prod _ fun b _ => hmeas_b b).aestronglyMeasurable
      (C_blk ^ 32) ?_
    have hae_all : ∀ᵐ ω ∂μ, ∀ (b : Fin 32) (j : Fin m), σ b j ω = -1 ∨ σ b j ω = 1 :=
      ae_all_iff.mpr fun b => ae_all_iff.mpr fun j => ((hM.block b).sign_rad j).mem
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)]
    have hblk_le : ∀ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω) ≤ C_blk := by
      intro b
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      unfold knBlockEnergy knBlockCoordR
      have hcoord : ∀ r : Fin 32,
          (∑ j : Fin m, if h b j ω = r then (σ b j ω : ℝ) * u j else 0) ^ 2 ≤ U ^ 2 := by
        intro r
        have habs : |∑ j : Fin m, if h b j ω = r then (σ b j ω : ℝ) * u j else 0| ≤ U := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          by_cases hhr : h b j ω = r
          · simp only [hhr, ↓reduceIte, abs_mul]
            have hsig1 : |(σ b j ω : ℝ)| = 1 := by
              rcases hω b j with h1 | h1 <;> rw [h1] <;> simp
            rw [hsig1, one_mul]
          · simp [hhr]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ r : Fin 32, (∑ j : Fin m, if h b j ω = r then (σ b j ω : ℝ) * u j else 0) ^ 2
          ≤ ∑ _r : Fin 32, U ^ 2 := Finset.sum_le_sum fun r _ => hcoord r
        _ = 32 * U ^ 2 := by simp
    calc ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)
        ≤ ∏ _b : Fin 32, C_blk :=
          Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun b _ => hblk_le b
      _ = C_blk ^ 32 := by simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun b _ => (Real.exp_pos _).le)
    hint_prod (Real.exp (2 * C))
  have hprod_int : ∫ ω, ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω) ∂μ ≤
      (29 / 25 : ℝ) ^ 1024 := by
    rw [hindep_exp.integral_fun_prod_eq_prod_integral (fun b => (hmeas_b b).aestronglyMeasurable)]
    calc ∏ b : Fin 32, ∫ ω, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω) ∂μ
        ≤ ∏ _b : Fin 32, (29 / 25 : ℝ) ^ 32 :=
          Finset.prod_le_prod (fun b _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            (fun b _ => (hblock b).2)
      _ = ((29 / 25 : ℝ) ^ 32) ^ 32 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (29 / 25 : ℝ) ^ 1024 := by rw [← pow_mul]
  have hprob_le : μ.real {ω | Real.exp (2 * C) ≤
      ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)} ≤
      Real.exp (-(2 * C)) * (29 / 25 : ℝ) ^ 1024 := by
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (2 * C) := Real.exp_pos _
    have h1 : Real.exp (2 * C) *
        μ.real {ω | Real.exp (2 * C) ≤ ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)} ≤
        (29 / 25 : ℝ) ^ 1024 := hmarkov.trans hprod_int
    calc μ.real {ω | Real.exp (2 * C) ≤ ∏ b : Fin 32, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)}
        ≤ (29 / 25 : ℝ) ^ 1024 / Real.exp (2 * C) := (le_div_iff₀' hpos).mpr h1
      _ = (Real.exp (2 * C))⁻¹ * (29 / 25 : ℝ) ^ 1024 := by rw [div_eq_mul_inv, mul_comm]
  exact (measureReal_mono hsub).trans hprob_le

/-- **Universal 0-axiom 128-bit Kane–Nelson completeness upper tail (`s = 32, B = 32, n = 1024`):**
For every dimension `m` and every nonzero vector `w : Fin m → ℤ`:
`Pr[11 · ‖w‖₂ ≤ ‖J w‖₂] ≤ 2⁻¹²⁹`. -/
theorem knMatrix_upper_tail_1024_129 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) (hw : w ≠ 0) :
    μ.real {ω | 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
  have hsub : {ω | 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} ⊆
      {ω | (121 : ℝ) * sqNorm w ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω} := by
    intro ω hω
    have hω' : 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω := hω
    change (121 : ℝ) * sqNorm w ≤ _
    have hsum_nn : 0 ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω :=
      Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (11 * l2Norm w) ^ 2 ≤ (knMatrixL2Norm h σ w ω) ^ 2 := by
      have hnn : 0 ≤ 11 * l2Norm w := mul_nonneg (by norm_num) (l2Norm_nonneg w)
      nlinarith [hω']
    rw [knMatrixL2Norm, Real.sq_sqrt hsum_nn, mul_pow, l2Norm_sq] at hsq
    linarith
  have htail := hM.upper_tail_32x32_gen w hw (C := 121) (by norm_num)
  have hnum : Real.exp (-(2 * (121 : ℝ))) * (29 / 25 : ℝ) ^ 1024 ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
    -- Keep all `norm_num` exponents ≤ 121:
    -- `2^129 * ((29/25)^32)^32 ≤ 2 * 1850^32 ≤ 1900^32 = (1900^16)^2 ≤ (2.718281^121)^2 ≤ exp(242)`.
    rw [Real.exp_neg, show (2 : ℝ) ^ (-(129 : ℤ)) = ((2 : ℝ) ^ 129)⁻¹ by norm_num]
    rw [inv_mul_le_iff₀ (Real.exp_pos _), le_mul_inv_iff₀ (by positivity)]
    have hpow1024 : (29 / 25 : ℝ) ^ 1024 = ((29 / 25 : ℝ) ^ 32) ^ 32 := by rw [← pow_mul]
    have h116 : (29 / 25 : ℝ) ^ 32 ≤ 1156 / 10 := by norm_num
    have hstep1 : (29 / 25 : ℝ) ^ 1024 * (2 : ℝ) ^ 129 ≤ (1900 : ℝ) ^ 32 := by
      have h129 : (2 : ℝ) ^ 129 = 2 * (16 : ℝ) ^ 32 := by norm_num
      rw [hpow1024, h129]
      calc ((29 / 25 : ℝ) ^ 32) ^ 32 * (2 * (16 : ℝ) ^ 32)
          ≤ (1156 / 10 : ℝ) ^ 32 * (2 * (16 : ℝ) ^ 32) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h116 32) (by positivity)
        _ = 2 * ((1156 / 10 : ℝ) ^ 32 * (16 : ℝ) ^ 32) := by ring
        _ = 2 * (18496 / 10 : ℝ) ^ 32 := by rw [← mul_pow]; norm_num
        _ ≤ (1900 : ℝ) ^ 32 := by norm_num
    have hstep2 : (1900 : ℝ) ^ 32 ≤ Real.exp (2 * (121 : ℝ)) := by
      have h242 : Real.exp (2 * (121 : ℝ)) = (Real.exp 1 ^ 121) ^ 2 := by
        rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
      have h1900 : (1900 : ℝ) ^ 32 = ((1900 : ℝ) ^ 16) ^ 2 := by rw [← pow_mul]
      rw [h242, h1900]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc (1900 : ℝ) ^ 16 ≤ (2.718281 : ℝ) ^ 121 := by norm_num
        _ ≤ Real.exp 1 ^ 121 := pow_le_pow_left₀ (by norm_num) exp_one_gt_2718281.le 121
    exact hstep1.trans hstep2
  exact ((measureReal_mono hsub).trans htail).trans hnum

/-- **Universal 0-axiom 128-bit Kane–Nelson completeness upper tail (`≤ 2⁻¹²⁸`, strict form):**
Valid for **every** vector `w : Fin m → ℤ` (including `w = 0`):
`Pr[11 · ‖w‖₂ < ‖J w‖₂] ≤ 2⁻¹²⁸`. -/
theorem knMatrix_upper_tail_1024 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) :
    μ.real {ω | 11 * l2Norm w < knMatrixL2Norm h σ w ω} ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by
  by_cases hw : w = 0
  · subst hw
    have hempty : {ω | 11 * l2Norm (0 : Fin m → ℤ) < knMatrixL2Norm h σ 0 ω} = ∅ := by
      ext ω
      simp [l2Norm, sqNorm, knMatrixL2Norm, knBlockEnergy, knBlockCoordR]
    rw [hempty, measureReal_empty]
    positivity
  · have hsub : {ω | 11 * l2Norm w < knMatrixL2Norm h σ w ω} ⊆
        {ω | 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} := by
      intro ω (hlt : 11 * l2Norm w < knMatrixL2Norm h σ w ω)
      exact le_of_lt hlt
    calc μ.real {ω | 11 * l2Norm w < knMatrixL2Norm h σ w ω}
        ≤ μ.real {ω | 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} := measureReal_mono hsub
      _ ≤ (2 : ℝ) ^ (-(129 : ℤ)) := knMatrix_upper_tail_1024_129 hM w hw
      _ ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by norm_num

/-- **Complete 0-axiom two-sided 128-bit Kane–Nelson JL norm-preservation theorem (`n = 1024`):**
For every dimension `m` and every nonzero integer vector `w : Fin m → ℤ`:
`Pr[‖J w‖₂ ≤ √5 · ‖w‖₂ ∨ 11 · ‖w‖₂ ≤ ‖J w‖₂] ≤ 2⁻¹²⁸`. -/
theorem knMatrix_two_sided_1024 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) (hw : w ≠ 0) :
    μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w ∨
        11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hlo : μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w} ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
    have hsub : {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w} ⊆
        {ω | ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω ≤ 5 * sqNorm w} := by
      intro ω hω
      have hω' : knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w := hω
      change _ ≤ 5 * sqNorm w
      have hsum_nn : 0 ≤ ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω :=
        Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hsq : (knMatrixL2Norm h σ w ω) ^ 2 ≤ (Real.sqrt 5 * l2Norm w) ^ 2 := by
        have hnn : 0 ≤ knMatrixL2Norm h σ w ω := Real.sqrt_nonneg _
        nlinarith [hω']
      rw [knMatrixL2Norm, Real.sq_sqrt hsum_nn, mul_pow, Real.sq_sqrt (by norm_num), l2Norm_sq] at hsq
      exact hsq
    exact (measureReal_mono hsub).trans (hM.case1_lower_tail_32x32 w hw)
  have hhi := knMatrix_upper_tail_1024_129 hM w hw
  have hunion : μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w ∨
      11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} ≤
      μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt 5 * l2Norm w} +
      μ.real {ω | 11 * l2Norm w ≤ knMatrixL2Norm h σ w ω} :=
    measureReal_union_le _ _
  have hadd : (2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) = (2 : ℝ) ^ (-(128 : ℤ)) := by norm_num
  linarith

/-- **Complete 0-axiom 128-bit Kane–Nelson JL theorem (Completeness + Mod-`q` Soundness):**
Bundles both halves needed by lattice-based zero-knowledge proof systems (RoKoko, LaBRADOR,
Greyhound) for `n = 1024 = 32 × 32`, with **0 axioms** and **0 `sorry`**:
1. **Completeness (ℓ₂ upper tail over `ℤ`):** for every `w : Fin m → ℤ`,
   `Pr[11 · ‖w‖₂ < ‖J w‖₂] ≤ 2⁻¹²⁸`.
2. **Mod-`q` soundness (ℓ₂ lower tail modulo `q`):** for every `q > 0`, every `w ∈ [-q/2, q/2]^m`,
   and every `0 < θ ≤ q / 56000` with `θ ≤ ‖w‖₂`:
   `Pr[‖J w mod q‖₂ ≤ √5 · θ] ≤ 2⁻¹²⁸`. -/
theorem knMatrix_complete_and_sound_1024 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ}
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) :
    (∀ w : Fin m → ℤ,
      μ.real {ω | 11 * l2Norm w < knMatrixL2Norm h σ w ω} ≤ (2 : ℝ) ^ (-(128 : ℤ))) ∧
    (∀ (q : ℕ), 0 < q → ∀ (w : Fin m → ℤ) (θ : ℝ),
      (∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2) → 0 < θ → θ ≤ (q : ℝ) / 56000 → θ ≤ l2Norm w →
      μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ} ≤ (2 : ℝ) ^ (-(128 : ℤ))) :=
  ⟨fun w => knMatrix_upper_tail_1024 hM w,
   fun _ hq w θ hw hθ hθq hlong => knMatrix_modq_soundness_1024 hq hM w θ hθ hθq hw hlong⟩

end Talon.KaneNelson
