/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss and Module-SIS core.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Talon.Defs
import Talon.Analytic.ChiCharFun
import Talon.AsymptoticJL

/-!
# Exact CLT-Free Cramér–Chernoff Lower Tail for Dense `Bin₁` (`n = 256`, `S_proj = 2.25×`, 0 axioms)

Machine-checked proof of the sharp `n = 256` CLT-free lower tail and modular soundness theorem for
dense `Bin₁` projections (`IsChiMatrix J μ`, `Pr[-1] = Pr[+1] = 1/4, Pr[0] = 1/2`), directly
justifying `BIN1_EXTRACTION_FACTOR = 2.25` in Talon (`crates/talon-math/src/kn/bin1.rs`):

1. **`cos_sq_le_exp_neg_sq`**: `cos(x)² ≤ exp(-x²)` for all `|x| ≤ 176/100`.
2. **`stdGauss_tail_bound_three_term`**: three-term asymptotic Mill Gaussian tail via exact
   antiderivative `F(z) = -(1/z - 1/z³ + 3/z⁵) exp(-z²/2)` with `F'(z) = (1 + 15/z⁶) exp(-z²/2)`.
3. **`chi_row_laplace_eq_stdGauss_prod_cos_sq`**: exact Hubbard–Stratonovich identity for any
   `IsChiMatrix` row inner product `X = ∑_j χ_j u_j`:
   `E[exp(-λ X²)] = ∫ z, (∏_j cos(√(λ/2) z u_j)²) ∂stdGauss`.
4. **`chi_row_laplace_le_5553`**: universal 3-case (`|B| ∈ {0, 1, 2}` at `τ = 58/100, λ = 23/10`)
   CLT-free Laplace bound `E[exp(-(23/10) ⟨r, u⟩²)] ≤ 5553/10000` for EVERY unit vector `u`.
5. **`bin1_256_integer_lower_tail`**: for every `m ≥ 1`, `J ← Bin₁^{256×m}`, and `w ≠ 0`:
   `Pr[‖Jw‖₂² ≤ (2687/100) ‖w‖₂²] ≤ (94/100) * 2^{-128}`.
   With verifier check `‖Jw‖₂² ≤ 136 β²`, this proves `‖w‖₂ ≤ √(136 / 26.87) β < 2.25 β`.
6. **`bin1_256_modq_soundness`**: for every `q > 0`, `0 < θ ≤ q / 1024`, and balanced `w ∈ [-q/2, q/2]^m`
   with `θ ≤ ‖w‖₂`:
   `Pr[‖Jw mod q‖₂ ≤ √(2687/100) θ] ≤ 2^{-128}`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Talon.Bin1CramerChernoff

open Talon.KaneNelson Talon.Asymptotic

/-! ### 1. Elementary Cosine–Gaussian Domination (`|x| ≤ 176/100`) -/

/-- `x * cos x ≤ sin x` on `[0, π / 2]`. -/
private theorem mul_cos_le_sin_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    x * Real.cos x ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), HasDerivAt f (t * Real.sin t) t := by
    intro t _
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s => s * Real.cos s) (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    rw [show t * Real.sin t = Real.cos t - (1 * Real.cos t + t * (-Real.sin t)) by ring]
    exact h1.sub h2
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hderiv t hmem).deriv]
      exact mul_nonneg hmem.1
        (Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 (by linarith [hmem.2, Real.pi_pos]))
  have h0 : f 0 ≤ f x := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at h0
  linarith

/-- `cos x ≤ exp (-x² / 2)` on `[0, π / 2]`. -/
private theorem cos_le_exp_neg_half_sq_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2 / 2)) := by
  let g : ℝ → ℝ := fun t => Real.cos t * Real.exp (t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      HasDerivAt g ((t * Real.cos t - Real.sin t) * Real.exp (t ^ 2 / 2)) t := by
    intro t _
    have h1 : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have h2 : HasDerivAt (fun s => Real.exp (s ^ 2 / 2)) (Real.exp (t ^ 2 / 2) * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2)
      simpa [mul_comm] using hp.exp
    rw [show (t * Real.cos t - Real.sin t) * Real.exp (t ^ 2 / 2) =
      (-Real.sin t) * Real.exp (t ^ 2 / 2) + Real.cos t * (Real.exp (t ^ 2 / 2) * t) by ring]
    exact h1.mul h2
  have hanti : AntitoneOn g (Set.Icc (0 : ℝ) (Real.pi / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact (Real.continuous_cos.mul (Real.continuous_exp.comp ((continuous_pow 2).div_const 2))).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem := interior_subset ht
      rw [(hderiv t hmem).deriv]
      have hle := mul_cos_le_sin_on_Icc hmem.1 hmem.2
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have hle : g x ≤ g 0 := hanti ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, Real.cos_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, mul_one] at hle
  have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
  have hprod : Real.cos x * Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))
      ≤ 1 * Real.exp (-(x ^ 2 / 2)) :=
    mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hprod
  exact hprod

/-- Elementary lower bound for `exp x` via `n`-term Taylor sum (`x ≥ 0`, `n > 0`). -/
theorem exp_neg_le_inv_taylor {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    Real.exp (-x) ≤ (∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ))⁻¹ := by
  have hsum : ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx n
  have hpos : 0 < ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) := by
    have h0 : (0 : ℕ) ∈ Finset.range n := Finset.mem_range.mpr hn
    refine Finset.sum_pos' (fun k _ => by positivity) ⟨0, h0, by simp⟩
  rw [Real.exp_neg]
  exact inv_anti₀ hpos hsum

/-- **Cosine–Gaussian domination**: for every `x ∈ ℝ` with `|x| ≤ 176 / 100`,
`Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2))`. -/
theorem cos_sq_le_exp_neg_sq {x : ℝ} (hx : |x| ≤ 176 / 100) :
    Real.cos x ^ 2 ≤ Real.exp (-(x ^ 2)) := by
  -- Reduce to `0 ≤ x` by evenness.
  suffices hpos : ∀ y : ℝ, 0 ≤ y → y ≤ 176 / 100 → Real.cos y ^ 2 ≤ Real.exp (-(y ^ 2)) by
    have := hpos |x| (abs_nonneg x) hx
    rwa [Real.cos_abs, sq_abs] at this
  intro y hy0 hy1
  by_cases hpi : y ≤ Real.pi / 2
  · have h1 := cos_le_exp_neg_half_sq_on_Icc hy0 hpi
    have hcos_nn : 0 ≤ Real.cos y := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hpi⟩
    have hsq : Real.cos y ^ 2 ≤ Real.exp (-(y ^ 2 / 2)) ^ 2 :=
      pow_le_pow_left₀ hcos_nn h1 2
    have hexp : Real.exp (-(y ^ 2 / 2)) ^ 2 = Real.exp (-(y ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    linarith
  · push Not at hpi
    -- On `(π/2, 1.76]`: `|cos y| = |sin(y - π/2)| ≤ y - π/2 ≤ 1.76 - 1.5707 = 0.1893`,
    -- so `cos y ^ 2 ≤ 0.036 < 0.045 ≤ exp(-(1.76)^2) ≤ exp(-y^2)`.
    have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
    have hdiff_nn : 0 ≤ y - Real.pi / 2 := by linarith
    have hdiff_le : y - Real.pi / 2 ≤ 19 / 100 := by linarith
    have hcos_eq : |Real.cos y| = |Real.sin (y - Real.pi / 2)| := by
      rw [Real.sin_sub_pi_div_two, abs_neg]
    have hsin_le : |Real.sin (y - Real.pi / 2)| ≤ y - Real.pi / 2 := by
      simpa [abs_of_nonneg hdiff_nn] using Real.abs_sin_le_abs (x := y - Real.pi / 2)
    have hcos_sq_le : Real.cos y ^ 2 ≤ (19 / 100 : ℝ) ^ 2 := by
      rw [← sq_abs (Real.cos y), hcos_eq]
      exact pow_le_pow_left₀ (abs_nonneg _) (hsin_le.trans hdiff_le) 2
    -- Lower bound `exp(-(176/100)^2) ≥ 0.045` using `exp((176/100)^2) ≤ 22.5` (via `exp(x/4)^4`)!
    have harg : (176 / 100 : ℝ) ^ 2 = 4 * (7744 / 10000 : ℝ) := by norm_num
    have hexp_q : Real.exp (7744 / 10000 : ℝ) ≤ 217 / 100 := by
      have hb := Real.exp_bound (x := (7744 / 10000 : ℝ)) (by norm_num) (n := 6) (by norm_num)
      have hle := (abs_sub_le_iff.mp hb).1
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_ofNat,
        pow_zero, pow_one, zero_add] at hle
      norm_num at hle
      linarith
    have hexp_tot : Real.exp ((176 / 100 : ℝ) ^ 2) ≤ (217 / 100 : ℝ) ^ 4 := by
      rw [harg, show (4 : ℝ) * (7744 / 10000 : ℝ) = ((4 : ℕ) : ℝ) * (7744 / 10000 : ℝ) by norm_num,
        Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hexp_q 4
    have hexp_lb : ((217 / 100 : ℝ) ^ 4)⁻¹ ≤ Real.exp (-((176 / 100 : ℝ) ^ 2)) := by
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) hexp_tot
    have hexp_mono : Real.exp (-((176 / 100 : ℝ) ^ 2)) ≤ Real.exp (-(y ^ 2)) := by
      apply Real.exp_le_exp.mpr
      have : y ^ 2 ≤ (176 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hy0 hy1 2
      linarith
    have hnum : (19 / 100 : ℝ) ^ 2 ≤ ((217 / 100 : ℝ) ^ 4)⁻¹ := by norm_num
    linarith

/-! ### 2. Three-Term Asymptotic Mill Gaussian Tail Bound -/

/-- Exact 3-term asymptotic Mill tail upper bound for `stdGauss`:
for every `R > 0`,
`stdGauss.real {z | R ≤ |z|} ≤ √(2 / π) * (1 / R - 1 / R³ + 3 / R⁵) * exp (-R² / 2)`. -/
theorem stdGauss_tail_bound_three_term {R : ℝ} (hR : 0 < R) :
    stdGauss.real {z : ℝ | R ≤ |z|} ≤
      Real.sqrt (2 / Real.pi) * (1 / R - 1 / R ^ 3 + 3 / R ^ 5) * Real.exp (-(R ^ 2 / 2)) := by
  -- Antiderivative `F z = -(1/z - 1/z³ + 3/z⁵) * exp(-z²/2)` satisfies `F' z = (1 + 15/z⁶) * exp(-z²/2) ≥ exp(-z²/2)`!
  let F : ℝ → ℝ := fun z => -(1 / z - 1 / z ^ 3 + 3 / z ^ 5) * Real.exp (-(z ^ 2 / 2))
  have hF_deriv : ∀ z : ℝ, z ≠ 0 →
      HasDerivAt F ((1 + 15 / z ^ 6) * Real.exp (-(z ^ 2 / 2))) z := by
    intro z hz
    have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-1 / z ^ 2) z := by
      have hi := hasDerivAt_inv hz
      have hf : (fun y : ℝ => y⁻¹) = fun t : ℝ => 1 / t := funext fun t => (one_div t).symm
      have hd : -(z ^ 2)⁻¹ = -1 / z ^ 2 := by field_simp [hz]
      rwa [hf, hd] at hi
    have h3 : HasDerivAt (fun t : ℝ => 1 / t ^ 3) (-3 / z ^ 4) z := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * z ^ 2) z := by
        simpa using hasDerivAt_pow 3 z
      have hi : HasDerivAt (fun y : ℝ => (y ^ 3)⁻¹) (-(3 * z ^ 2) / (z ^ 3) ^ 2) z :=
        hp.inv (pow_ne_zero 3 hz)
      have hf : (fun y : ℝ => (y ^ 3)⁻¹) = fun t : ℝ => 1 / t ^ 3 := funext fun t => (one_div _).symm
      have hd : -(3 * z ^ 2) / (z ^ 3) ^ 2 = -3 / z ^ 4 := by field_simp [hz]
      rwa [hf, hd] at hi
    have h5 : HasDerivAt (fun t : ℝ => 3 / t ^ 5) (-15 / z ^ 6) z := by
      have hp : HasDerivAt (fun t : ℝ => t ^ 5) (5 * z ^ 4) z := by
        simpa using hasDerivAt_pow 5 z
      have hi : HasDerivAt (fun y : ℝ => 3 * (y ^ 5)⁻¹) (3 * (-(5 * z ^ 4) / (z ^ 5) ^ 2)) z :=
        (hp.inv (pow_ne_zero 5 hz)).const_mul 3
      have hf : (fun y : ℝ => 3 * (y ^ 5)⁻¹) = fun t : ℝ => 3 / t ^ 5 :=
        funext fun t => (div_eq_mul_inv 3 (t ^ 5)).symm
      have hd : 3 * (-(5 * z ^ 4) / (z ^ 5) ^ 2) = -15 / z ^ 6 := by field_simp [hz]; ring
      rwa [hf, hd] at hi
    have hpoly : HasDerivAt (fun t : ℝ => -(1 / t - 1 / t ^ 3 + 3 / t ^ 5))
        (1 / z ^ 2 - 3 / z ^ 4 + 15 / z ^ 6) z := by
      have hraw := ((h1.sub h3).add h5).neg
      have hd : -(-1 / z ^ 2 - -3 / z ^ 4 + -15 / z ^ 6) = 1 / z ^ 2 - 3 / z ^ 4 + 15 / z ^ 6 := by ring
      rwa [hd] at hraw
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) (-z * Real.exp (-(z ^ 2 / 2))) z := by
      have hp0 : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-(((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2)) z :=
        ((hasDerivAt_pow 2 z).div_const 2).neg
      have hp : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-z) z := by
        have hd : -(((2 : ℕ) : ℝ) * z ^ (2 - 1) / 2) = -z := by norm_num
        rwa [hd] at hp0
      have he := hp.exp
      rw [mul_comm] at he
      exact he
    have hmul := hpoly.mul hexp
    have hd : (1 / z ^ 2 - 3 / z ^ 4 + 15 / z ^ 6) * Real.exp (-(z ^ 2 / 2)) +
        -(1 / z - 1 / z ^ 3 + 3 / z ^ 5) * (-z * Real.exp (-(z ^ 2 / 2))) =
        (1 + 15 / z ^ 6) * Real.exp (-(z ^ 2 / 2)) := by
      field_simp [hz]; ring
    rwa [hd] at hmul
  -- For every `M ≥ R`, `∫_{R}^{M} exp(-z²/2) ≤ F M - F R ≤ -F R` (since `F M ≤ 0` for `M ≥ 1`? Wait: check `1/z - 1/z³ + 3/z⁵ > 0` for ALL `z > 0`!).
  have hpoly_pos : ∀ z : ℝ, 0 < z → 0 < 1 / z - 1 / z ^ 3 + 3 / z ^ 5 := by
    intro z hz
    have hq : 1 / z - 1 / z ^ 3 + 3 / z ^ 5 = ((z ^ 2 - 1 / 2) ^ 2 + 11 / 4) / z ^ 5 := by
      field_simp [hz.ne']; ring
    rw [hq]
    positivity
  have hF_nonpos : ∀ z : ℝ, 0 < z → F z ≤ 0 := fun z hz =>
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hpoly_pos z hz).le) (Real.exp_pos _).le
  -- Bound `∫ z in Set.Ici R, exp(-z²/2) ≤ -F R` via `integral_Ici_eq_integral_Ioi` / monotone convergence!
  have hint_half : IntegrableOn (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) (Set.Ici R) volume := by
    have hfull : Integrable (fun z : ℝ => Real.exp (-(1 / 2 : ℝ) * z ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have heq : (fun z : ℝ => Real.exp (-(z ^ 2 / 2))) = fun z => Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
      funext z; congr 1; ring
    rw [heq]
    exact hfull.integrableOn
  have hhalf_le : ∫ z in Set.Ici R, Real.exp (-(z ^ 2 / 2)) ≤ -F R := by
    -- By FTC on `[R, T]` and taking `T → ∞` via `intervalIntegral.tendsto_integral_filter_of_dominated_convergence`
    -- Even simpler: `∫ z in Ici R, f z = lim_{T → ∞} ∫ z in R..T, f z`!
    have hlim : Filter.Tendsto (fun T : ℝ => ∫ z in R..T, Real.exp (-(z ^ 2 / 2)))
        Filter.atTop (nhds (∫ z in Set.Ioi R, Real.exp (-(z ^ 2 / 2)))) :=
      intervalIntegral_tendsto_integral_Ioi R (hint_half.mono_set Set.Ioi_subset_Ici_self) Filter.tendsto_id
    have h_ev : ∀ᶠ T : ℝ in Filter.atTop, ∫ z in R..T, Real.exp (-(z ^ 2 / 2)) ≤ -F R := by
      filter_upwards [Filter.eventually_ge_atTop R] with T hRT
      have hftc : ∫ z in R..T, (1 + 15 / z ^ 6) * Real.exp (-(z ^ 2 / 2)) = F T - F R := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro z hz
          rw [Set.uIcc_of_le hRT] at hz
          exact hF_deriv z (lt_of_lt_of_le hR hz.1).ne'
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hRT]
          refine ContinuousOn.mul ?_ (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).continuousOn
          refine continuousOn_const.add (continuousOn_const.div (continuous_pow 6).continuousOn ?_)
          intro z hz; exact pow_ne_zero 6 (lt_of_lt_of_le hR hz.1).ne'
      have hle_int : ∫ z in R..T, Real.exp (-(z ^ 2 / 2)) ≤
          ∫ z in R..T, (1 + 15 / z ^ 6) * Real.exp (-(z ^ 2 / 2)) := by
        apply intervalIntegral.integral_mono_on hRT
        · exact (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).continuousOn.intervalIntegrable
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le hRT]
          refine ContinuousOn.mul ?_ (Real.continuous_exp.comp ((continuous_pow 2).div_const 2).neg).continuousOn
          refine continuousOn_const.add (continuousOn_const.div (continuous_pow 6).continuousOn ?_)
          intro z hz; exact pow_ne_zero 6 (lt_of_lt_of_le hR hz.1).ne'
        · intro z hz
          have hz_pos : 0 < z := lt_of_lt_of_le hR hz.1
          have h1 : 1 ≤ 1 + 15 / z ^ 6 := by linarith [show (0 : ℝ) ≤ 15 / z ^ 6 by positivity]
          nlinarith [Real.exp_pos (-(z ^ 2 / 2))]
      have hFT_le : F T ≤ 0 := hF_nonpos T (lt_of_lt_of_le hR hRT)
      linarith
    have hIoi_le : ∫ z in Set.Ioi R, Real.exp (-(z ^ 2 / 2)) ≤ -F R :=
      le_of_tendsto hlim h_ev
    rwa [MeasureTheory.integral_Ici_eq_integral_Ioi]
  -- Convert `stdGauss.real {z | R ≤ |z|}` to `(2 / √(2π)) * ∫ z in Ici R, exp(-z²/2)`!
  have hpdf : stdGauss = volume.withDensity (fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z)) := by
    rw [stdGauss, gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    rfl
  have hmeas_set : MeasurableSet {z : ℝ | R ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hstd_eq : stdGauss.real {z : ℝ | R ≤ |z|} =
      ∫ z in {z : ℝ | R ≤ |z|}, gaussianPDFReal 0 1 z := by
    rw [measureReal_def, hpdf, withDensity_apply _ hmeas_set]
    rw [← MeasureTheory.integral_eq_lintegral_of_nonneg_ae]
    · exact Filter.Eventually.of_forall fun z => gaussianPDFReal_nonneg 0 1 z
    · exact (measurable_gaussianPDFReal 0 1).aestronglyMeasurable
  have hsplit : {z : ℝ | R ≤ |z|} = Set.Iic (-R) ∪ Set.Ici R := by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iic (-R)) (Set.Ici R) := by
    rw [Set.disjoint_left]; intro z hz1 hz2; simp at hz1 hz2; linarith
  have hpdf_int : Integrable (gaussianPDFReal 0 1) volume := integrable_gaussianPDFReal 0 1
  have hsym : ∫ z in Set.Iic (-R), gaussianPDFReal 0 1 z = ∫ z in Set.Ici R, gaussianPDFReal 0 1 z := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici]
    have hmul := Measure.integral_comp_mul_left (Set.indicator (Set.Iic (-R)) (gaussianPDFReal 0 1)) (-1 : ℝ)
    have h1 : |(-1 : ℝ)⁻¹| = 1 := by norm_num
    simp only [h1, one_smul, neg_mul, one_mul] at hmul
    rw [← hmul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : R ≤ z
    · have h1 : -z ∈ Set.Iic (-R) := by simp [hz]
      have h2 : z ∈ Set.Ici R := hz
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, gaussianPDFReal, sub_zero, neg_sq]
    · have h1 : -z ∉ Set.Iic (-R) := by simp [hz]
      have h2 : z ∉ Set.Ici R := hz
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hstd_eq, hsplit, setIntegral_union hdisj measurableSet_Ici hpdf_int.integrableOn hpdf_int.integrableOn, hsym]
  have hpdf_def : ∀ z : ℝ, gaussianPDFReal 0 1 z =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
    intro z
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [neg_div]
  simp_rw [hpdf_def, integral_const_mul]
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ * (-F R) + (Real.sqrt (2 * Real.pi))⁻¹ * (-F R) =
      Real.sqrt (2 / Real.pi) * (1 / R - 1 / R ^ 3 + 3 / R ^ 5) * Real.exp (-(R ^ 2 / 2)) := by
    have h2pi : (2 : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      field_simp [hpi_pos.ne', hs2_pos.ne']
      linarith
    calc (Real.sqrt (2 * Real.pi))⁻¹ * (-F R) + (Real.sqrt (2 * Real.pi))⁻¹ * (-F R)
        = (2 * (Real.sqrt (2 * Real.pi))⁻¹) * (-F R) := by ring
      _ = Real.sqrt (2 / Real.pi) * (-F R) := by rw [h2pi]
      _ = Real.sqrt (2 / Real.pi) * (1 / R - 1 / R ^ 3 + 3 / R ^ 5) * Real.exp (-(R ^ 2 / 2)) := by
          simp only [F]; ring
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  linarith [mul_le_mul_of_nonneg_left hhalf_le hnn]

/-! ### 3. Exact Hubbard–Stratonovich Identity for `IsChiMatrix` Rows -/

/-- Exact characteristic-function product identity for a `χ` row inner product `X = ∑_j χ_j u_j`:
for every real frequency `t : ℝ`,
`∫ ω, cos(t * X ω) ∂μ = ∏ j, cos(t * u j / 2)²` and `∫ ω, sin(t * X ω) ∂μ = 0`. -/
private theorem chi_row_char_fun {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (u : Fin m → ℝ) (i : Fin n) (t : ℝ) :
    (∫ ω, Real.cos (t * ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ∂μ =
      ∏ j : Fin m, Real.cos (t * u j / 2) ^ 2) ∧
    (∫ ω, Real.sin (t * ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ∂μ = 0) := by
  let C : Fin m → Ω → ℝ := fun j ω => ((J ω i j : ℤ) : ℝ)
  have hC_chi : ∀ j, IsChiEntry (C j) μ := fun j => hJ.entry (i, j)
  have hC_ind : iIndepFun C μ := by
    have hg : Function.Injective (fun j : Fin m => (i, j)) := fun _ _ h => congrArg Prod.snd h
    simpa [C] using hJ.indep.precomp hg
  -- Prove by induction on `S : Finset (Fin m)`!
  suffices ∀ S : Finset (Fin m),
      (∫ ω, Real.cos (t * ∑ j ∈ S, C j ω * u j) ∂μ = ∏ j ∈ S, Real.cos (t * u j / 2) ^ 2) ∧
      (∫ ω, Real.sin (t * ∑ j ∈ S, C j ω * u j) ∂μ = 0) by
    exact this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    let A : Ω → ℝ := fun ω => (t * u a) * C a ω
    let B : Ω → ℝ := fun ω => t * ∑ j ∈ T, C j ω * u j
    have hsum : ∀ ω, t * ∑ j ∈ insert a T, C j ω * u j = A ω + B ω := by
      intro ω; simp only [A, B, Finset.sum_insert ha]; ring
    have hInd_AB : IndepFun A B μ := by
      have hdisj : Disjoint ({a} : Finset (Fin m)) T := Finset.disjoint_singleton_left.mpr ha
      have hFT := hC_ind.indepFun_finset₀ {a} T hdisj (fun j => (hC_chi j).aemeasurable)
      let g1 : (({a} : Finset (Fin m)) → ℝ) → ℝ :=
        fun f => (t * u a) * f ⟨a, Finset.mem_singleton_self a⟩
      let g2 : (T → ℝ) → ℝ := fun f => t * ∑ j : T, f j * u j.1
      have hg1 : Measurable g1 := measurable_const.mul (measurable_pi_apply _)
      have hg2 : Measurable g2 := measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ => (measurable_pi_apply j).mul measurable_const)
      have hcomp := hFT.comp hg1 hg2
      have h2eq : B = fun ω => g2 (fun j : T => C j.1 ω) := by
        funext ω; dsimp only [B, g2]
        rw [Finset.sum_coe_sort T (fun j => C j ω * u j)]
      simpa [Function.comp_def, A, g1, h2eq] using hcomp
    have hA_ae : AEMeasurable A μ := (hC_chi a).aemeasurable.const_mul _
    have hB_ae : AEMeasurable B μ :=
      (Finset.aemeasurable_fun_sum T fun j _ => (hC_chi j).aemeasurable.mul_const (u j)).const_mul _
    have hint_trig : ∀ (f : ℝ → ℝ) (X : Ω → ℝ), Continuous f → (∀ x, |f x| ≤ 1) →
        AEMeasurable X μ → Integrable (fun ω => f (X ω)) μ := by
      intro f X hf hbdd hX
      exact Integrable.mono' (integrable_const 1)
        (hf.measurable.comp_aemeasurable hX).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hbdd _)
    have hmul_int : ∀ (f g : ℝ → ℝ), Continuous f → Continuous g →
        (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
        Integrable (fun ω => f (A ω) * g (B ω)) μ := by
      intro f g hf hg hfb hgb
      refine Integrable.mono' (integrable_const 1)
        ((hf.measurable.comp_aemeasurable hA_ae).mul (hg.measurable.comp_aemeasurable hB_ae)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_one₀ (hfb _) (abs_nonneg _) (hgb _)
    have hcos_A : ∫ ω, Real.cos (A ω) ∂μ = Real.cos (t * u a / 2) ^ 2 :=
      (hC_chi a).integral_cos_eq_sq (t * u a)
    have hsin_A : ∫ ω, Real.sin (A ω) ∂μ = 0 :=
      (hC_chi a).integral_sin (t * u a)
    have hcc := (hInd_AB.comp Real.continuous_cos.measurable Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
      (Real.continuous_cos.measurable.comp_aemeasurable hA_ae).aestronglyMeasurable
      (Real.continuous_cos.measurable.comp_aemeasurable hB_ae).aestronglyMeasurable
    have hss := (hInd_AB.comp Real.continuous_sin.measurable Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
      (Real.continuous_sin.measurable.comp_aemeasurable hA_ae).aestronglyMeasurable
      (Real.continuous_sin.measurable.comp_aemeasurable hB_ae).aestronglyMeasurable
    have hsc := (hInd_AB.comp Real.continuous_sin.measurable Real.continuous_cos.measurable).integral_fun_mul_eq_mul_integral
      (Real.continuous_sin.measurable.comp_aemeasurable hA_ae).aestronglyMeasurable
      (Real.continuous_cos.measurable.comp_aemeasurable hB_ae).aestronglyMeasurable
    have hcs := (hInd_AB.comp Real.continuous_cos.measurable Real.continuous_sin.measurable).integral_fun_mul_eq_mul_integral
      (Real.continuous_cos.measurable.comp_aemeasurable hA_ae).aestronglyMeasurable
      (Real.continuous_sin.measurable.comp_aemeasurable hB_ae).aestronglyMeasurable
    simp only [Function.comp_apply] at hcc hss hsc hcs
    constructor
    · simp_rw [hsum, Real.cos_add]
      rw [integral_sub
        (hmul_int Real.cos Real.cos Real.continuous_cos Real.continuous_cos Real.abs_cos_le_one Real.abs_cos_le_one)
        (hmul_int Real.sin Real.sin Real.continuous_sin Real.continuous_sin Real.abs_sin_le_one Real.abs_sin_le_one)]
      rw [hcc, hss, hcos_A, hsin_A, ih.1, zero_mul, sub_zero, Finset.prod_insert ha]
    · simp_rw [hsum, Real.sin_add]
      rw [integral_add
        (hmul_int Real.sin Real.cos Real.continuous_sin Real.continuous_cos Real.abs_sin_le_one Real.abs_cos_le_one)
        (hmul_int Real.cos Real.sin Real.continuous_cos Real.continuous_sin Real.abs_cos_le_one Real.abs_sin_le_one)]
      rw [hsc, hcs, hsin_A, ih.2, zero_mul, mul_zero, add_zero]

/-- Exact Gaussian characteristic function: `∫ z, cos (t * z) ∂stdGauss = exp (-t² / 2)`. -/
private theorem integral_cos_mul_stdGauss (t : ℝ) :
    ∫ z : ℝ, Real.cos (t * z) ∂stdGauss = Real.exp (-(t ^ 2 / 2)) := by
  have h := ProbabilityTheory.charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) t
  -- `charFun (gaussianReal 0 1) t = exp (-(t² / 2))` as a complex number; take real part!
  have hre := congrArg Complex.re h
  simp only [charFun_apply_real] at hre
  have hlhs : (∫ z : ℝ, Complex.exp (↑t * ↑z * Complex.I) ∂stdGauss).re =
      ∫ z : ℝ, Real.cos (t * z) ∂stdGauss := by
    have hint : Integrable (fun z : ℝ => Complex.exp (↑t * ↑z * Complex.I)) stdGauss := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
      · rw [show (↑t * ↑z * Complex.I : ℂ) = ↑(t * z) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    have hcomm := Complex.reCLM.integral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [show (↑t * ↑z * Complex.I : ℂ) = ↑(t * z) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hrhs : (Complex.exp (↑t * ↑(0 : ℝ) * Complex.I - ↑((1 : ℝ≥0) : ℝ) * ↑t ^ 2 / 2)).re =
      Real.exp (-(t ^ 2 / 2)) := by
    have heq : (↑t * ↑(0 : ℝ) * Complex.I - ↑((1 : ℝ≥0) : ℝ) * ↑t ^ 2 / 2 : ℂ) =
        ↑(-(t ^ 2 / 2) : ℝ) := by push_cast; ring
    rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re]
  change ∫ z : ℝ, Real.cos (t * z) ∂gaussianReal 0 1 = Real.exp (-(t ^ 2 / 2))
  change (∫ z : ℝ, Complex.exp (↑t * ↑z * Complex.I) ∂gaussianReal 0 1).re =
      ∫ z : ℝ, Real.cos (t * z) ∂gaussianReal 0 1 at hlhs
  linarith

/-- **Exact Hubbard–Stratonovich identity for `IsChiMatrix`**:
for every `λ > 0` and every `u : Fin m → ℝ`,
`∫ ω, exp (-λ * (∑_j χ_j u_j)²) ∂μ = ∫ z, (∏_j cos(√(λ/2) * z * u_j)²) ∂stdGauss`. -/
theorem chi_row_laplace_eq_stdGauss_prod_cos_sq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (u : Fin m → ℝ) (i : Fin n) {lam : ℝ} (hlam : 0 < lam) :
    ∫ ω, Real.exp (-lam * (∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ^ 2) ∂μ =
      ∫ z : ℝ, (∏ j : Fin m, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2) ∂stdGauss := by
  let X : Ω → ℝ := fun ω => ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j
  have hX_ae : AEMeasurable X μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hJ.entry (i, j)).aemeasurable.mul_const (u j)
  have h1 : ∀ ω, Real.exp (-lam * X ω ^ 2) =
      ∫ z : ℝ, Real.cos (Real.sqrt (2 * lam) * X ω * z) ∂stdGauss := by
    intro ω
    rw [integral_cos_mul_stdGauss]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * lam)]
    ring
  change ∫ ω, Real.exp (-lam * X ω ^ 2) ∂μ = _
  simp_rw [h1]
  -- Swap `∫ ω` and `∫ z` via Fubini (`integral_integral_swap`)!
  have hprod_int : Integrable (fun p : Ω × ℝ => Real.cos (Real.sqrt (2 * lam) * X p.1 * p.2))
      (μ.prod stdGauss) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hm1 : AEMeasurable (fun p : Ω × ℝ => X p.1) (μ.prod stdGauss) :=
      hX_ae.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hm2 : AEMeasurable (fun p : Ω × ℝ => p.2) (μ.prod stdGauss) :=
      measurable_snd.aemeasurable
    exact (Real.continuous_cos.measurable.comp_aemeasurable
      ((hm1.const_mul _).mul hm2)).aestronglyMeasurable
  rw [integral_integral_swap hprod_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  have hcomm : (fun ω => Real.cos (Real.sqrt (2 * lam) * X ω * z)) =
      fun ω => Real.cos ((Real.sqrt (2 * lam) * z) * X ω) := by
    funext ω; congr 1; ring
  rw [hcomm, (chi_row_char_fun hJ u i (Real.sqrt (2 * lam) * z)).1]
  refine Finset.prod_congr rfl fun j _ => ?_
  congr 2
  have hs : Real.sqrt (2 * lam) / 2 = Real.sqrt (lam / 2) := by
    have hsq : (Real.sqrt (2 * lam) / 2) ^ 2 = (Real.sqrt (lam / 2)) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (2 * lam) / 2), hsq,
      Real.sqrt_sq (Real.sqrt_nonneg _)]
  calc Real.sqrt (2 * lam) * z * u j / 2 = (Real.sqrt (2 * lam) / 2) * z * u j := by ring
    _ = Real.sqrt (lam / 2) * z * u j := by rw [hs]

/-! ### 4. Universal 3-Case MGF Bound at `λ = 23/10` (`≤ 5553/10000`) -/

/-- Exact Gaussian integral of `exp(-a z²) * cos(b z)`:
`∫ z, exp(-a z²) * cos(b z) ∂stdGauss = (1 + 2a)^{-1/2} * exp(-b² / (2(1 + 2a)))` for `a ≥ 0`. -/
private theorem integral_exp_neg_quad_mul_cos_stdGauss {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ∫ z : ℝ, Real.exp (-a * z ^ 2) * Real.cos (b * z) ∂stdGauss =
      (1 / Real.sqrt (1 + 2 * a)) * Real.exp (-(b ^ 2 / (2 * (1 + 2 * a)))) := by
  have h12a : 0 < 1 + 2 * a := by linarith
  have hs_pos : 0 < Real.sqrt (1 + 2 * a) := Real.sqrt_pos.mpr h12a
  -- Express as `volume` integral and rescale `y = √(1 + 2a) * z`!
  have hpdf : stdGauss = volume.withDensity (fun z => ENNReal.ofReal (gaussianPDFReal 0 1 z)) := by
    rw [stdGauss, gaussianReal_of_var_ne_zero (0 : ℝ) (one_ne_zero : (1 : ℝ≥0) ≠ 0)]
    rfl
  have hvol : ∫ z : ℝ, Real.exp (-a * z ^ 2) * Real.cos (b * z) ∂stdGauss =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ z : ℝ, Real.exp (-((1 + 2 * a) * z ^ 2 / 2)) * Real.cos (b * z) := by
    rw [hpdf, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp_rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    rw [show (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) * (Real.exp (-a * z ^ 2) * Real.cos (b * z))
        = (Real.sqrt (2 * Real.pi))⁻¹ * ((Real.exp (-z ^ 2 / 2) * Real.exp (-a * z ^ 2)) * Real.cos (b * z)) by ring,
      ← Real.exp_add]
    congr 3; ring
  rw [hvol]
  -- Rescale `z = y / √(1 + 2a)` using `Measure.integral_comp_div`!
  have hscale : ∫ z : ℝ, Real.exp (-((1 + 2 * a) * z ^ 2 / 2)) * Real.cos (b * z) =
      (Real.sqrt (1 + 2 * a))⁻¹ *
        ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * Real.cos ((b / Real.sqrt (1 + 2 * a)) * y) := by
    have hcomp := Measure.integral_comp_div (fun z : ℝ =>
      Real.exp (-((1 + 2 * a) * z ^ 2 / 2)) * Real.cos (b * z)) (Real.sqrt (1 + 2 * a))
    rw [abs_of_pos hs_pos, smul_eq_mul] at hcomp
    -- `hcomp : ∫ y, f (y / s) = s * ∫ z, f z` -> multiply by `s⁻¹`!
    have hfun : (fun y : ℝ => Real.exp (-((1 + 2 * a) * (y / Real.sqrt (1 + 2 * a)) ^ 2 / 2)) *
        Real.cos (b * (y / Real.sqrt (1 + 2 * a)))) =
        fun y : ℝ => Real.exp (-(y ^ 2 / 2)) * Real.cos ((b / Real.sqrt (1 + 2 * a)) * y) := by
      funext y
      rw [div_pow, Real.sq_sqrt h12a.le, mul_div_cancel₀ _ h12a.ne', mul_div_assoc', mul_comm (b / _)]
      ring_nf
    rw [hfun] at hcomp
    rw [hcomp, inv_mul_cancel_left₀ hs_pos.ne']
  rw [hscale]
  -- Recognize `(√(2π))⁻¹ * ∫ exp(-y²/2) cos(t y) = ∫ cos(t y) ∂stdGauss = exp(-t²/2)`!
  have hcos_std : (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * Real.cos ((b / Real.sqrt (1 + 2 * a)) * y) =
      Real.exp (-((b / Real.sqrt (1 + 2 * a)) ^ 2 / 2)) := by
    have hback := integral_cos_mul_stdGauss (b / Real.sqrt (1 + 2 * a))
    rw [hpdf, integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDFReal 0 1).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hback
    simp_rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 _), smul_eq_mul] at hback
    rw [← hback, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
    ring_nf
  calc (Real.sqrt (2 * Real.pi))⁻¹ *
        ((Real.sqrt (1 + 2 * a))⁻¹ *
          ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * Real.cos ((b / Real.sqrt (1 + 2 * a)) * y))
      = (Real.sqrt (1 + 2 * a))⁻¹ *
        ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * Real.cos ((b / Real.sqrt (1 + 2 * a)) * y)) := by ring
    _ = (Real.sqrt (1 + 2 * a))⁻¹ * Real.exp (-((b / Real.sqrt (1 + 2 * a)) ^ 2 / 2)) := by
        rw [hcos_std]
    _ = (1 / Real.sqrt (1 + 2 * a)) * Real.exp (-(b ^ 2 / (2 * (1 + 2 * a)))) := by
        rw [one_div, div_pow, Real.sq_sqrt h12a.le, div_div, mul_comm (1 + 2 * a) 2]

/-- Exact 1-coordinate + Gaussian-remainder integral:
`∫ z, cos(√(λ/2) a z)² * exp(-(λ/2) r z²) ∂stdGauss
 = (1 / √(1 + λ r)) * (1/2 + (1/2) exp(-λ a² / (1 + λ r)))`. -/
private theorem integral_cos_sq_mul_exp_stdGauss {lam a r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    ∫ z : ℝ, Real.cos (Real.sqrt (lam / 2) * a * z) ^ 2 *
        Real.exp (-(lam / 2 * r) * z ^ 2) ∂stdGauss =
      (1 / Real.sqrt (1 + lam * r)) *
        (1 / 2 + 1 / 2 * Real.exp (-(lam * a ^ 2 / (1 + lam * r)))) := by
  have hcos2 : ∀ z : ℝ, Real.cos (Real.sqrt (lam / 2) * a * z) ^ 2 =
      1 / 2 + 1 / 2 * Real.cos (2 * Real.sqrt (lam / 2) * a * z) := by
    intro z
    rw [Real.cos_sq]
    congr 1; ring_nf
  have hrew : ∀ z : ℝ, Real.cos (Real.sqrt (lam / 2) * a * z) ^ 2 *
      Real.exp (-(lam / 2 * r) * z ^ 2) =
      (1 / 2) * (Real.exp (-(lam / 2 * r) * z ^ 2) * Real.cos (0 * z)) +
      (1 / 2) * (Real.exp (-(lam / 2 * r) * z ^ 2) * Real.cos ((2 * Real.sqrt (lam / 2) * a) * z)) := by
    intro z; rw [hcos2 z, zero_mul, Real.cos_zero, mul_one]; ring
  simp_rw [hrew]
  have hint_t : ∀ b : ℝ, Integrable (fun z : ℝ => Real.exp (-(lam / 2 * r) * z ^ 2) * Real.cos (b * z)) stdGauss := by
    intro b
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlr : 0 ≤ lam / 2 * r := by positivity
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z, hlr])) (abs_nonneg _)
        (Real.abs_cos_le_one _)
  rw [integral_add ((hint_t 0).const_mul _) ((hint_t _).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_exp_neg_quad_mul_cos_stdGauss (by positivity : 0 ≤ lam / 2 * r) 0,
    integral_exp_neg_quad_mul_cos_stdGauss (by positivity : 0 ≤ lam / 2 * r) _]
  have h2a : 1 + 2 * (lam / 2 * r) = 1 + lam * r := by ring
  have hb2 : (2 * Real.sqrt (lam / 2) * a) ^ 2 = 2 * lam * a ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam / 2)]; ring
  rw [h2a, hb2]
  have hzero : -(0 ^ 2 / (2 * (1 + lam * r))) = 0 := by ring
  rw [hzero, Real.exp_zero, mul_one]
  have hfrac : 2 * lam * a ^ 2 / (2 * (1 + lam * r)) = lam * a ^ 2 / (1 + lam * r) := by
    field_simp
  rw [hfrac]; ring

/-- Exact 2-coordinate + Gaussian-remainder integral (`cos²(c a z) * cos²(c b z) * exp(-c² r z²)`). -/
private theorem integral_cos_sq_two_mul_exp_stdGauss {lam a b r : ℝ} (hlam : 0 < lam) (hr : 0 ≤ r) :
    ∫ z : ℝ, Real.cos (Real.sqrt (lam / 2) * a * z) ^ 2 *
        Real.cos (Real.sqrt (lam / 2) * b * z) ^ 2 *
        Real.exp (-(lam / 2 * r) * z ^ 2) ∂stdGauss =
      (1 / Real.sqrt (1 + lam * r)) * (
        1 / 4
        + 1 / 4 * Real.exp (-(lam * a ^ 2 / (1 + lam * r)))
        + 1 / 4 * Real.exp (-(lam * b ^ 2 / (1 + lam * r)))
        + 1 / 8 * Real.exp (-(lam * (a + b) ^ 2 / (1 + lam * r)))
        + 1 / 8 * Real.exp (-(lam * (a - b) ^ 2 / (1 + lam * r)))) := by
  set c := Real.sqrt (lam / 2)
  have hc2 : 2 * c ^ 2 = lam := by
    dsimp only [c]; rw [Real.sq_sqrt (by positivity : 0 ≤ lam / 2)]; ring
  -- Expand `cos²(x) cos²(y) = (1/4)(1 + cos(2x) + cos(2y) + (1/2)cos(2x+2y) + (1/2)cos(2x-2y))`!
  have htrig : ∀ z : ℝ,
      Real.cos (c * a * z) ^ 2 * Real.cos (c * b * z) ^ 2 =
        1 / 4 * Real.cos (0 * z)
        + 1 / 4 * Real.cos ((2 * c * a) * z)
        + 1 / 4 * Real.cos ((2 * c * b) * z)
        + 1 / 8 * Real.cos ((2 * c * (a + b)) * z)
        + 1 / 8 * Real.cos ((2 * c * (a - b)) * z) := by
    intro z
    rw [Real.cos_sq, Real.cos_sq, zero_mul, Real.cos_zero]
    have hprod : Real.cos (2 * (c * a * z)) * Real.cos (2 * (c * b * z)) =
        (Real.cos (2 * c * (a + b) * z) + Real.cos (2 * c * (a - b) * z)) / 2 := by
      have hadd := Real.cos_add (2 * (c * a * z)) (2 * (c * b * z))
      have hsub := Real.cos_sub (2 * (c * a * z)) (2 * (c * b * z))
      have hs1 : 2 * (c * a * z) + 2 * (c * b * z) = 2 * c * (a + b) * z := by ring
      have hs2 : 2 * (c * a * z) - 2 * (c * b * z) = 2 * c * (a - b) * z := by ring
      rw [hs1] at hadd; rw [hs2] at hsub; linarith
    have h1 : 2 * (c * a * z) = 2 * c * a * z := by ring
    have h2 : 2 * (c * b * z) = 2 * c * b * z := by ring
    have hexp : (1 / 2 + Real.cos (2 * (c * a * z)) / 2) * (1 / 2 + Real.cos (2 * (c * b * z)) / 2) =
        1 / 4 + 1 / 4 * Real.cos (2 * (c * a * z)) + 1 / 4 * Real.cos (2 * (c * b * z)) +
        1 / 4 * (Real.cos (2 * (c * a * z)) * Real.cos (2 * (c * b * z))) := by ring
    rw [hexp, hprod, h1, h2]; ring
  let term : ℝ → ℝ → ℝ := fun freq z => Real.exp (-(lam / 2 * r) * z ^ 2) * Real.cos (freq * z)
  have hint_t : ∀ freq : ℝ, Integrable (term freq) stdGauss := by
    intro freq
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hlr : 0 ≤ lam / 2 * r := by positivity
      exact mul_le_one₀ (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z, hlr])) (abs_nonneg _)
        (Real.abs_cos_le_one _)
  have hfun : (fun z : ℝ => Real.cos (c * a * z) ^ 2 * Real.cos (c * b * z) ^ 2 *
      Real.exp (-(lam / 2 * r) * z ^ 2)) =
      fun z =>
        ((((1 / 4) * term 0 z + (1 / 4) * term (2 * c * a) z) + (1 / 4) * term (2 * c * b) z)
          + (1 / 8) * term (2 * c * (a + b)) z) + (1 / 8) * term (2 * c * (a - b)) z := by
    funext z; rw [htrig z]; dsimp only [term]; ring
  rw [hfun]
  have hi1 : Integrable (fun z => (1 / 4) * term 0 z + (1 / 4) * term (2 * c * a) z) stdGauss :=
    ((hint_t 0).const_mul (1 / 4)).add ((hint_t (2 * c * a)).const_mul (1 / 4))
  have hi2 : Integrable (fun z => ((1 / 4) * term 0 z + (1 / 4) * term (2 * c * a) z) +
      (1 / 4) * term (2 * c * b) z) stdGauss :=
    hi1.add ((hint_t (2 * c * b)).const_mul (1 / 4))
  have hi3 : Integrable (fun z => (((1 / 4) * term 0 z + (1 / 4) * term (2 * c * a) z) +
      (1 / 4) * term (2 * c * b) z) + (1 / 8) * term (2 * c * (a + b)) z) stdGauss :=
    hi2.add ((hint_t (2 * c * (a + b))).const_mul (1 / 8))
  rw [integral_add hi3 ((hint_t _).const_mul _), integral_add hi2 ((hint_t _).const_mul _),
    integral_add hi1 ((hint_t _).const_mul _), integral_add ((hint_t _).const_mul _) ((hint_t _).const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have heval : ∀ freq : ℝ, ∫ z, term freq z ∂stdGauss =
      (1 / Real.sqrt (1 + lam * r)) * Real.exp (-(freq ^ 2 / (2 * (1 + lam * r)))) := by
    intro freq
    have h := integral_exp_neg_quad_mul_cos_stdGauss (by positivity : 0 ≤ lam / 2 * r) freq
    have h2a : 1 + 2 * (lam / 2 * r) = 1 + lam * r := by ring
    rwa [h2a] at h
  simp_rw [heval]
  have hf0 : -(0 ^ 2 / (2 * (1 + lam * r))) = 0 := by ring
  have hfq : ∀ x : ℝ, (2 * c * x) ^ 2 / (2 * (1 + lam * r)) = lam * x ^ 2 / (1 + lam * r) := by
    intro x
    have hnum : (2 * c * x) ^ 2 = 2 * (2 * c ^ 2) * x ^ 2 := by ring
    rw [hnum, hc2]; field_simp
  rw [hf0, Real.exp_zero, mul_one, hfq a, hfq b, hfq (a + b), hfq (a - b)]
  ring

/-- Helper: tangent bound for `√t` at any rational point `sm > 0`:
`√t ≤ sm / 2 + t / (2 * sm)` for all `t ≥ 0`. -/
private theorem sqrt_le_tangent {t sm : ℝ} (ht : 0 ≤ t) (hsm : 0 < sm) :
    Real.sqrt t ≤ sm / 2 + t / (2 * sm) := by
  have hsq : 0 ≤ (Real.sqrt t - sm) ^ 2 := sq_nonneg _
  have hrt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
  have hmul : 2 * sm * Real.sqrt t ≤ sm ^ 2 + t := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : 0 ≤ 2 * sm)
  have hlhs : 2 * sm * Real.sqrt t / (2 * sm) = Real.sqrt t := by field_simp [hsm.ne']
  have hrhs : (sm ^ 2 + t) / (2 * sm) = sm / 2 + t / (2 * sm) := by field_simp [hsm.ne']
  linarith

/-- Helper: chord bound for `exp(p - q * t)` on `[t0, t1]` via `convexOn_exp`:
for `t ∈ [t0, t1]` (`t0 < t1`), `exp(p - q * t) ≤ exp(p - q * t0) + ((exp(p - q * t1) - exp(p - q * t0)) / (t1 - t0)) * (t - t0)`. -/
private theorem exp_affine_le_chord {p q t0 t1 t : ℝ} (h01 : t0 < t1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    Real.exp (p - q * t) ≤
      ((t1 - t) / (t1 - t0)) * Real.exp (p - q * t0) +
      ((t - t0) / (t1 - t0)) * Real.exp (p - q * t1) := by
  have hden : 0 < t1 - t0 := sub_pos.mpr h01
  let α : ℝ := (t1 - t) / (t1 - t0)
  let β : ℝ := (t - t0) / (t1 - t0)
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr ht1) hden.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr ht0) hden.le
  have hsum : α + β = 1 := by dsimp only [α, β]; field_simp [hden.ne']; ring
  have hcomb : α * (p - q * t0) + β * (p - q * t1) = p - q * t := by
    dsimp only [α, β]; field_simp [hden.ne']; ring
  have hc := convexOn_exp.2 (Set.mem_univ (p - q * t0)) (Set.mem_univ (p - q * t1)) hα hβ hsum
  simp only [smul_eq_mul] at hc
  rwa [hcomb] at hc

/-- **Case `|B| = 1` numerical bound (`λ = 23/10, τ = 58/100`):**
for every `t ∈ [79/200, 1]`,
`√t * (1/2 + (1/2) exp(1 - (33/10) t)) ≤ 55049 / 100000`. -/
private theorem case_b1_bound {t : ℝ} (ht0 : 79 / 200 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt t * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t)) ≤ 55049 / 100000 := by
  -- Reusable piece checker: given `t ∈ [a, b]`, rational `sm > 0`, rational `y0 ≥ 1/2 + (1/2) exp(1 - 3.3 a)`,
  -- rational `y1 ≥ 1/2 + (1/2) exp(1 - 3.3 b)`, combine `sqrt_le_tangent` and `exp_affine_le_chord`!
  have hpiece : ∀ (a b sm y0 y1 : ℝ), a < b → a ≤ t → t ≤ b → 0 < sm →
      1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * a) ≤ y0 →
      1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * b) ≤ y1 →
      ((sm / 2 + t / (2 * sm)) * (((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1) ≤ 55049 / 100000) →
      Real.sqrt t * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t)) ≤ 55049 / 100000 := by
    intro a b sm y0 y1 hab hta htb hsm hy0 hy1 hquad
    have ht_nn : 0 ≤ t := by linarith
    have hsq := sqrt_le_tangent ht_nn hsm
    have hch := exp_affine_le_chord (p := 1) (q := 33 / 10) hab hta htb
    have hden : 0 < b - a := sub_pos.mpr hab
    have hw0 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr htb) hden.le
    have hw1 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr hta) hden.le
    have hwsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hden.ne']; ring
    have hlin : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t) ≤
        ((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1 := by
      calc 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t)
          ≤ ((b - t) / (b - a)) * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * a)) +
            ((t - a) / (b - a)) * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * b)) := by
              have hhalf : (1 / 2 : ℝ) = ((b - t) / (b - a)) * (1 / 2) + ((t - a) / (b - a)) * (1 / 2) := by
                linarith
              linarith
        _ ≤ ((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1 :=
            add_le_add (mul_le_mul_of_nonneg_left hy0 hw0) (mul_le_mul_of_nonneg_left hy1 hw1)
    have hpos_rhs : 0 ≤ 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t) := by positivity
    calc Real.sqrt t * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t))
        ≤ (sm / 2 + t / (2 * sm)) * (((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1) :=
          mul_le_mul hsq hlin hpos_rhs (by positivity)
      _ ≤ 55049 / 100000 := hquad
  -- Rational endpoint upper bounds via 7-term Taylor `exp_neg_le_inv_taylor`
  have h_e : ∀ (x u : ℝ), 0 ≤ x →
      (∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ))⁻¹ ≤ u →
      1 / 2 + 1 / 2 * Real.exp (-x) ≤ 1 / 2 + 1 / 2 * u := fun x u hx hu => by
    linarith [exp_neg_le_inv_taylor hx (by norm_num : 0 < 8)]
  have hy_0 : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * (79 / 200)) ≤ 8692 / 10000 := by
    have h1 := h_e (607 / 2000 : ℝ) (7384 / 10000) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    have harg : (1 - (33 / 10 : ℝ) * (79 / 200)) = -(607 / 2000 : ℝ) := by norm_num
    rw [harg]; linarith
  have hy_1 : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * (11 / 20)) ≤ 7214 / 10000 := by
    have h1 := h_e (163 / 200 : ℝ) (4428 / 10000) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    have harg : (1 - (33 / 10 : ℝ) * (11 / 20)) = -(163 / 200 : ℝ) := by norm_num
    rw [harg]; linarith
  have hy_2 : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * (18 / 25)) ≤ 6264 / 10000 := by
    have h1 := h_e (344 / 250 : ℝ) (2528 / 10000) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    have harg : (1 - (33 / 10 : ℝ) * (18 / 25)) = -(344 / 250 : ℝ) := by norm_num
    rw [harg]; linarith
  have hy_3 : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * (22 / 25)) ≤ 5748 / 10000 := by
    have h1 := h_e (476 / 250 : ℝ) (1496 / 10000) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    have harg : (1 - (33 / 10 : ℝ) * (22 / 25)) = -(476 / 250 : ℝ) := by norm_num
    rw [harg]; linarith
  have hy_4 : 1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * 1) ≤ 5504 / 10000 := by
    have h1 := h_e (23 / 10 : ℝ) (1008 / 10000) (by norm_num) (by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
    have harg : (1 - (33 / 10 : ℝ) * 1) = -(23 / 10 : ℝ) := by norm_num
    rw [harg]; linarith
  -- Split `[79/200, 1]` into the 4 exact pieces!
  by_cases h1 : t ≤ 11 / 20
  · exact hpiece (79 / 200) (11 / 20) (68 / 100) (8692 / 10000) (7214 / 10000)
      (by norm_num) ht0 h1 (by norm_num) hy_0 hy_1 (by ring_nf; nlinarith [sq_nonneg (t - 422 / 1000)])
  · push Not at h1
    by_cases h2 : t ≤ 18 / 25
    · exact hpiece (11 / 20) (18 / 25) (80 / 100) (7214 / 10000) (6264 / 10000)
        (by norm_num) h1.le h2 (by norm_num) hy_1 hy_2 (by ring_nf; nlinarith [sq_nonneg (t - 600 / 1000)])
    · push Not at h2
      by_cases h3 : t ≤ 22 / 25
      · exact hpiece (18 / 25) (22 / 25) (90 / 100) (6264 / 10000) (5748 / 10000)
          (by norm_num) h2.le h3 (by norm_num) hy_2 hy_3 (by ring_nf; nlinarith [sq_nonneg (t - 926 / 1000)])
      · push Not at h3
        exact hpiece (22 / 25) 1 1 (5748 / 10000) (5504 / 10000)
          (by norm_num) h3.le ht1 (by norm_num) hy_3 hy_4 (by ring_nf; nlinarith [sq_nonneg (1 - t), ht1])

/-- **Case `|B| = 2` numerical bound (`λ = 23/10, τ = 58/100`):**
for every `t ∈ [57/100, 1]`,
`√t * (3/8 + (1/4) exp(-c1 t) + (1/4) exp(1 - c2 t) + (1/8) exp(1 - c3 t)) ≤ 55049 / 100000`,
where `c1 = 2.3 * 0.58²`, `c2 = 3.3 - c1`, `c3 = 3.3 + 2 c1`. -/
private theorem case_b2_bound {t : ℝ} (ht0 : 57 / 100 ≤ t) (ht1 : t ≤ 1) :
    let t2 : ℝ := (58 / 100 : ℝ) ^ 2
    let c1 : ℝ := (23 / 10 : ℝ) * t2
    let c2 : ℝ := 33 / 10 - c1
    let c3 : ℝ := 33 / 10 + 2 * c1
    Real.sqrt t * (3 / 8 + 1 / 4 * Real.exp (-c1 * t)
      + 1 / 4 * Real.exp (1 - c2 * t) + 1 / 8 * Real.exp (1 - c3 * t)) ≤ 55049 / 100000 := by
  intro t2 c1 c2 c3
  have hpiece : ∀ (a b sm y0 y1 : ℝ), a < b → a ≤ t → t ≤ b → 0 < sm →
      (3 / 8 + 1 / 4 * Real.exp (-c1 * a) + 1 / 4 * Real.exp (1 - c2 * a) + 1 / 8 * Real.exp (1 - c3 * a)) ≤ y0 →
      (3 / 8 + 1 / 4 * Real.exp (-c1 * b) + 1 / 4 * Real.exp (1 - c2 * b) + 1 / 8 * Real.exp (1 - c3 * b)) ≤ y1 →
      ((sm / 2 + t / (2 * sm)) * (((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1) ≤ 55049 / 100000) →
      Real.sqrt t * (3 / 8 + 1 / 4 * Real.exp (-c1 * t)
        + 1 / 4 * Real.exp (1 - c2 * t) + 1 / 8 * Real.exp (1 - c3 * t)) ≤ 55049 / 100000 := by
    intro a b sm y0 y1 hab hta htb hsm hy0 hy1 hquad
    have ht_nn : 0 ≤ t := by linarith
    have hsq := sqrt_le_tangent ht_nn hsm
    have hden : 0 < b - a := sub_pos.mpr hab
    have hw0 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr htb) hden.le
    have hw1 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr hta) hden.le
    have hwsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hden.ne']; ring
    have hc1 := exp_affine_le_chord (p := 0) (q := c1) hab hta htb
    have hc2 := exp_affine_le_chord (p := 1) (q := c2) hab hta htb
    have hc3 := exp_affine_le_chord (p := 1) (q := c3) hab hta htb
    simp only [zero_sub, ← neg_mul] at hc1
    have hlin : (3 / 8 + 1 / 4 * Real.exp (-c1 * t) + 1 / 4 * Real.exp (1 - c2 * t) + 1 / 8 * Real.exp (1 - c3 * t)) ≤
        ((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1 := by
      have h38 : (3 / 8 : ℝ) = ((b - t) / (b - a)) * (3 / 8) + ((t - a) / (b - a)) * (3 / 8) := by linarith
      calc 3 / 8 + 1 / 4 * Real.exp (-c1 * t) + 1 / 4 * Real.exp (1 - c2 * t) + 1 / 8 * Real.exp (1 - c3 * t)
          ≤ ((b - t) / (b - a)) * (3 / 8 + 1 / 4 * Real.exp (-c1 * a) + 1 / 4 * Real.exp (1 - c2 * a) + 1 / 8 * Real.exp (1 - c3 * a))
          + ((t - a) / (b - a)) * (3 / 8 + 1 / 4 * Real.exp (-c1 * b) + 1 / 4 * Real.exp (1 - c2 * b) + 1 / 8 * Real.exp (1 - c3 * b)) := by
            linarith
        _ ≤ ((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1 :=
            add_le_add (mul_le_mul_of_nonneg_left hy0 hw0) (mul_le_mul_of_nonneg_left hy1 hw1)
    calc Real.sqrt t * (3 / 8 + 1 / 4 * Real.exp (-c1 * t)
          + 1 / 4 * Real.exp (1 - c2 * t) + 1 / 8 * Real.exp (1 - c3 * t))
        ≤ (sm / 2 + t / (2 * sm)) * (((b - t) / (b - a)) * y0 + ((t - a) / (b - a)) * y1) :=
          mul_le_mul hsq hlin (by positivity) (by positivity)
      _ ≤ 55049 / 100000 := hquad
  -- Endpoint Taylor upper bounds (7 terms) at `57/100`, `78/100`, `1`:
  have htay : ∀ (x u : ℝ), 0 ≤ x →
      (∑ k ∈ Finset.range 8, x ^ k / (Nat.factorial k : ℝ))⁻¹ ≤ u → Real.exp (-x) ≤ u :=
    fun x u hx hu => (exp_neg_le_inv_taylor hx (by norm_num : 0 < 8)).trans hu
  have hy_0 : 3 / 8 + 1 / 4 * Real.exp (-c1 * (57 / 100)) + 1 / 4 * Real.exp (1 - c2 * (57 / 100))
      + 1 / 8 * Real.exp (1 - c3 * (57 / 100)) ≤ 7184 / 10000 := by
    have e1 : Real.exp (-c1 * (57 / 100)) ≤ 6434 / 10000 := by
      have ha : -c1 * (57 / 100) = -(c1 * (57 / 100)) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c1, t2]; norm_num)
      dsimp only [c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e2 : Real.exp (1 - c2 * (57 / 100)) ≤ 6442 / 10000 := by
      have ha : 1 - c2 * (57 / 100) = -(c2 * (57 / 100) - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c2, c1, t2]; norm_num)
      dsimp only [c2, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e3 : Real.exp (1 - c3 * (57 / 100)) ≤ 1720 / 10000 := by
      have ha : 1 - c3 * (57 / 100) = -(c3 * (57 / 100) - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c3, c1, t2]; norm_num)
      dsimp only [c3, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    linarith
  have hy_1 : 3 / 8 + 1 / 4 * Real.exp (-c1 * (78 / 100)) + 1 / 4 * Real.exp (1 - c2 * (78 / 100))
      + 1 / 8 * Real.exp (1 - c3 * (78 / 100)) ≤ 6145 / 10000 := by
    have e1 : Real.exp (-c1 * (78 / 100)) ≤ 5470 / 10000 := by
      have ha : -c1 * (78 / 100) = -(c1 * (78 / 100)) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c1, t2]; norm_num)
      dsimp only [c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e2 : Real.exp (1 - c2 * (78 / 100)) ≤ 3790 / 10000 := by
      have ha : 1 - c2 * (78 / 100) = -(c2 * (78 / 100) - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c2, c1, t2]; norm_num)
      dsimp only [c2, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e3 : Real.exp (1 - c3 * (78 / 100)) ≤ 635 / 10000 := by
      have ha : 1 - c3 * (78 / 100) = -(c3 * (78 / 100) - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c3, c1, t2]; norm_num)
      dsimp only [c3, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    linarith
  have hy_2 : 3 / 8 + 1 / 4 * Real.exp (-c1 * 1) + 1 / 4 * Real.exp (1 - c2 * 1)
      + 1 / 8 * Real.exp (1 - c3 * 1) ≤ 5478 / 10000 := by
    have e1 : Real.exp (-c1 * 1) ≤ 4614 / 10000 := by
      have ha : -c1 * 1 = -c1 := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c1, t2]; norm_num)
      dsimp only [c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e2 : Real.exp (1 - c2 * 1) ≤ 2175 / 10000 := by
      have ha : 1 - c2 * 1 = -(c2 - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c2, c1, t2]; norm_num)
      dsimp only [c2, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    have e3 : Real.exp (1 - c3 * 1) ≤ 240 / 10000 := by
      have ha : 1 - c3 * 1 = -(c3 - 1) := by ring
      rw [ha]; apply htay _ _ (by dsimp only [c3, c1, t2]; norm_num)
      dsimp only [c3, c1, t2]; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    linarith
  by_cases h1 : t ≤ 78 / 100
  · exact hpiece (57 / 100) (78 / 100) (82 / 100) (7184 / 10000) (6145 / 10000)
      (by norm_num) ht0 h1 (by norm_num) hy_0 hy_1 (by ring_nf; nlinarith [sq_nonneg (t - 675 / 1000)])
  · push Not at h1
    exact hpiece (78 / 100) 1 (94 / 100) (6145 / 10000) (5478 / 10000)
      (by norm_num) h1.le ht1 (by norm_num) hy_1 hy_2 (by ring_nf; nlinarith [sq_nonneg (t - 962 / 1000)])

/-- Convexity inequality for two exponentials: for `c ≥ 0`, `t2 ≤ u`, `t2 ≤ v`,
`exp(-c u) + exp(-c v) ≤ exp(-c t2) + exp(-c (u + v - t2))`. -/
private theorem exp_pair_convex_le {c t2 u v : ℝ} (_hc : 0 ≤ c) (hu : t2 ≤ u) (hv : t2 ≤ v) :
    Real.exp (-c * u) + Real.exp (-c * v) ≤ Real.exp (-c * t2) + Real.exp (-c * (u + v - t2)) := by
  by_cases hlen : u + v - 2 * t2 = 0
  · have hu' : u = t2 := by linarith
    have hv' : v = t2 := by linarith
    rw [hu', hv']; ring_nf; exact le_rfl
  · have hpos : 0 < u + v - 2 * t2 := lt_of_le_of_ne (by linarith) (Ne.symm hlen)
    let θ : ℝ := (u - t2) / (u + v - 2 * t2)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hu) hpos.le
    have hθ1 : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have h1θ : 0 ≤ 1 - θ := sub_nonneg.mpr hθ1
    have hθ_mul : θ * (u + v - 2 * t2) = u - t2 := div_mul_cancel₀ _ hpos.ne'
    have h1θ_mul : (1 - θ) * (u + v - 2 * t2) = v - t2 := by linarith
    have hu_eq : -c * u = (1 - θ) * (-c * t2) + θ * (-c * (u + v - t2)) :=
      mul_right_cancel₀ hpos.ne' (by linear_combination -(-c * t2) * h1θ_mul - (-c * (u + v - t2)) * hθ_mul)
    have hv_eq : -c * v = θ * (-c * t2) + (1 - θ) * (-c * (u + v - t2)) :=
      mul_right_cancel₀ hpos.ne' (by linear_combination -(-c * t2) * hθ_mul - (-c * (u + v - t2)) * h1θ_mul)
    have h1 := convexOn_exp.2 (Set.mem_univ (-c * t2)) (Set.mem_univ (-c * (u + v - t2))) h1θ hθ0 (by ring)
    have h2 := convexOn_exp.2 (Set.mem_univ (-c * t2)) (Set.mem_univ (-c * (u + v - t2))) hθ0 h1θ (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [← hu_eq] at h1; rw [← hv_eq] at h2
    linarith

/-- **Universal 3-case CLT-free Laplace bound for `Bin₁` (`λ = 23/10`)**:
For EVERY `m ≥ 1`, EVERY `J ← Bin₁^{n×m}`, EVERY unit vector `u : Fin m → ℝ` (`∑ u_j² = 1`),
and EVERY row `i : Fin n`:
`∫ ω, exp(-(23/10) * (∑_j J_{i,j} u_j)²) ∂μ ≤ 5553 / 10000`. -/
theorem chi_row_laplace_le_5553 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (u : Fin m → ℝ) (hu : ∑ j : Fin m, u j ^ 2 = 1) (i : Fin n) :
    ∫ ω, Real.exp (-(23 / 10 : ℝ) * (∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ^ 2) ∂μ ≤
      5553 / 10000 := by
  classical
  set lam : ℝ := 23 / 10
  set tau : ℝ := 58 / 100
  set R : ℝ := (176 / 100 : ℝ) / (tau * Real.sqrt (lam / 2))
  have hlam : 0 < lam := by norm_num [lam]
  have htau : 0 < tau := by norm_num [tau]
  have hR_pos : 0 < R := by positivity
  rw [chi_row_laplace_eq_stdGauss_prod_cos_sq hJ u i hlam]
  -- Partition `Fin m` into large coords `B = {j | tau < |u j|}` and small coords `S = Bᶜ`.
  let B : Finset (Fin m) := Finset.univ.filter fun j => tau < |u j|
  let S : Finset (Fin m) := Finset.univ.filter fun j => ¬(tau < |u j|)
  have hBS_disj : Disjoint B S := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hBS_union : B ∪ S = Finset.univ := Finset.filter_union_filter_not_eq _ _
  -- `|B| ≤ 2` since `3 * (58/100)² = 1.0092 > 1`!
  have hB_card : B.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    have hsum_ge : (B.card : ℝ) * tau ^ 2 < ∑ j ∈ B, u j ^ 2 := by
      have hne : B.Nonempty := Finset.card_pos.mp (by omega)
      have hlt : ∑ j ∈ B, tau ^ 2 < ∑ j ∈ B, u j ^ 2 := by
        refine Finset.sum_lt_sum_of_nonempty hne fun j hj => ?_
        have h1 : tau < |u j| := (Finset.mem_filter.mp hj).2
        rw [← sq_abs (u j)]
        exact sq_lt_sq' (by linarith) h1
      simpa [Finset.sum_const, nsmul_eq_mul] using hlt
    have hsum_le : ∑ j ∈ B, u j ^ 2 ≤ 1 := by
      rw [← hu]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    have h3 : (3 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hgt
    have htau2 : (3 : ℝ) * tau ^ 2 > 1 := by dsimp only [tau]; norm_num
    nlinarith
  let rem : ℝ := ∑ j ∈ S, u j ^ 2
  have hrem_nn : 0 ≤ rem := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum_BS : (∑ j ∈ B, u j ^ 2) + rem = 1 := by
    rw [← Finset.sum_union hBS_disj, hBS_union, hu]
  -- Pointwise domination on `|z| ≤ R` and `≤ 1` on `|z| > R`!
  let g_full : ℝ → ℝ := fun z => ∏ j : Fin m, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2
  let g_dom : ℝ → ℝ := fun z =>
    (∏ j ∈ B, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2) * Real.exp (-(lam / 2 * rem) * z ^ 2)
  have hg_full_le1 : ∀ z : ℝ, g_full z ≤ 1 := fun z =>
    Finset.prod_le_one (fun _ _ => sq_nonneg _) (fun j _ => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
  have hg_full_nn : ∀ z : ℝ, 0 ≤ g_full z := fun z => Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hg_dom_nn : ∀ z : ℝ, 0 ≤ g_dom z := fun z =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  have hpt_in : ∀ z : ℝ, |z| ≤ R → g_full z ≤ g_dom z := by
    intro z hz
    have hprod_split : g_full z =
        (∏ j ∈ B, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2) *
        (∏ j ∈ S, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2) := by
      dsimp only [g_full]; rw [← hBS_union, Finset.prod_union hBS_disj]
    rw [hprod_split]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    have hS_le : ∏ j ∈ S, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2 ≤
        ∏ j ∈ S, Real.exp (-((Real.sqrt (lam / 2) * z * u j) ^ 2)) := by
      refine Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun j hj => ?_
      have huj : |u j| ≤ tau := not_lt.mp (Finset.mem_filter.mp hj).2
      apply cos_sq_le_exp_neg_sq
      have h1 : |Real.sqrt (lam / 2) * z * u j| = Real.sqrt (lam / 2) * |z| * |u j| := by
        rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      rw [h1]
      have h2 : Real.sqrt (lam / 2) * |z| * |u j| ≤ Real.sqrt (lam / 2) * R * tau := by
        have hmul1 : Real.sqrt (lam / 2) * |z| ≤ Real.sqrt (lam / 2) * R :=
          mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _)
        exact mul_le_mul hmul1 huj (abs_nonneg _) (by positivity)
      have h3 : Real.sqrt (lam / 2) * R * tau = 176 / 100 := by
        dsimp only [R]; field_simp [htau.ne', (Real.sqrt_pos.mpr (by positivity : 0 < lam / 2)).ne']
      linarith
    calc ∏ j ∈ S, Real.cos (Real.sqrt (lam / 2) * z * u j) ^ 2
        ≤ ∏ j ∈ S, Real.exp (-((Real.sqrt (lam / 2) * z * u j) ^ 2)) := hS_le
      _ = Real.exp (∑ j ∈ S, -((Real.sqrt (lam / 2) * z * u j) ^ 2)) := (Real.exp_sum _ _).symm
      _ = Real.exp (-(lam / 2 * rem) * z ^ 2) := by
          congr 1
          have hterm : ∀ j ∈ S, -((Real.sqrt (lam / 2) * z * u j) ^ 2) = -(lam / 2) * z ^ 2 * u j ^ 2 := by
            intro j _
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ lam / 2)]; ring
          rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
          dsimp only [rem]; ring
  -- Split `∫ g_full ≤ ∫ g_dom + stdGauss.real {z | R ≤ |z|}`!
  have hmeas_tail : MeasurableSet {z : ℝ | R ≤ |z|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have hint_full : Integrable g_full stdGauss := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hg_full_nn z)]; exact hg_full_le1 z)
    exact (continuous_finsetProd Finset.univ fun j _ =>
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).pow 2).aestronglyMeasurable
  have hint_dom : Integrable g_dom stdGauss := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Filter.Eventually.of_forall fun z => ?_)
    · exact ((continuous_finsetProd B fun j _ =>
        (Real.continuous_cos.comp ((continuous_const.mul continuous_id).mul continuous_const)).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (hg_dom_nn z)]
      have hlr : 0 ≤ lam / 2 * rem := by positivity
      exact mul_le_one₀
        (Finset.prod_le_one (fun _ _ => sq_nonneg _) fun _ _ => by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _))
        (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z, hlr]))
  have hsplit_int : ∫ z, g_full z ∂stdGauss ≤ (∫ z, g_dom z ∂stdGauss) + stdGauss.real {z : ℝ | R ≤ |z|} := by
    have hpt_all : ∀ z : ℝ, g_full z ≤ g_dom z + Set.indicator {z : ℝ | R ≤ |z|} (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases hz : R ≤ |z|
      · rw [Set.indicator_of_mem (show z ∈ {z : ℝ | R ≤ |z|} from hz)]
        linarith [hg_full_le1 z, hg_dom_nn z]
      · rw [Set.indicator_of_notMem (show z ∉ {z : ℝ | R ≤ |z|} from hz), add_zero]
        exact hpt_in z (le_of_not_ge hz)
    have hint_ind : Integrable (Set.indicator {z : ℝ | R ≤ |z|} (fun _ => (1 : ℝ))) stdGauss :=
      (integrable_const (1 : ℝ)).indicator hmeas_tail
    calc ∫ z, g_full z ∂stdGauss
        ≤ ∫ z, (g_dom z + Set.indicator {z : ℝ | R ≤ |z|} (fun _ => (1 : ℝ)) z) ∂stdGauss :=
          integral_mono hint_full (hint_dom.add hint_ind) hpt_all
      _ = (∫ z, g_dom z ∂stdGauss) + stdGauss.real {z : ℝ | R ≤ |z|} := by
          rw [integral_add hint_dom hint_ind, integral_indicator hmeas_tail, setIntegral_const,
            smul_eq_mul, mul_one]
  -- Bound the tail term `stdGauss.real {z | R ≤ |z|} ≤ 48 / 10000` (exact: `0.00476`)!
  have htail_le : stdGauss.real {z : ℝ | R ≤ |z|} ≤ 48 / 10000 := by
    have hmill := stdGauss_tail_bound_three_term hR_pos
    have hR2 : R ^ 2 = 154880 / 19343 := by
      dsimp only [R, tau, lam]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 23 / 10 / 2)]
      norm_num
    have hR_ge : (2829 / 1000 : ℝ) ≤ R := by
      have hsq : (2829 / 1000 : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR2]; norm_num
      nlinarith [sq_nonneg (R - 2829 / 1000)]
    have hR_le : R ≤ 2830 / 1000 := by
      have hsq : R ^ 2 ≤ (2830 / 1000 : ℝ) ^ 2 := by rw [hR2]; norm_num
      nlinarith [sq_nonneg (2830 / 1000 - R)]
    have hcoef_le : 1 / R - 1 / R ^ 3 + 3 / R ^ 5 ≤ 3260 / 10000 := by
      have h1 : 1 / R ≤ 1 / (2829 / 1000 : ℝ) := one_div_le_one_div_of_le (by norm_num) hR_ge
      have h3 : 1 / (2830 / 1000 : ℝ) ^ 3 ≤ 1 / R ^ 3 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hR_pos.le hR_le 3)
      have h5 : 3 / R ^ 5 ≤ 3 / (2829 / 1000 : ℝ) ^ 5 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) hR_ge 5)
      linarith [show 1 / (2829 / 1000 : ℝ) - 1 / (2830 / 1000 : ℝ) ^ 3 + 3 / (2829 / 1000 : ℝ) ^ 5 ≤ 3260 / 10000 by norm_num]
    have hsqrt_pi : Real.sqrt (2 / Real.pi) ≤ 798 / 1000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      have hpi := Real.pi_gt_d4
      rw [div_le_iff₀ Real.pi_pos]; linarith
    have hexp_le : Real.exp (-(R ^ 2 / 2)) ≤ 1834 / 100000 := by
      have h4 : (4 : ℝ) ≤ R ^ 2 / 2 := by rw [hR2]; norm_num
      have hm : Real.exp (-(R ^ 2 / 2)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
      have ht := exp_neg_le_inv_taylor (x := (4 : ℝ)) (by norm_num) (by norm_num : 0 < 12)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
      norm_num at ht
      linarith
    have hcoef_nn : 0 ≤ 1 / R - 1 / R ^ 3 + 3 / R ^ 5 := by
      have hq : 1 / R - 1 / R ^ 3 + 3 / R ^ 5 = ((R ^ 2 - 1 / 2) ^ 2 + 11 / 4) / R ^ 5 := by
        field_simp [hR_pos.ne']; ring
      rw [hq]; positivity
    have hprod1 : Real.sqrt (2 / Real.pi) * (1 / R - 1 / R ^ 3 + 3 / R ^ 5) ≤ (798 / 1000) * (3260 / 10000) :=
      mul_le_mul hsqrt_pi hcoef_le hcoef_nn (by norm_num)
    have hprod2 : Real.sqrt (2 / Real.pi) * (1 / R - 1 / R ^ 3 + 3 / R ^ 5) * Real.exp (-(R ^ 2 / 2)) ≤
        (798 / 1000) * (3260 / 10000) * (1834 / 100000) :=
      mul_le_mul hprod1 hexp_le (Real.exp_pos _).le (by norm_num)
    linarith [show (798 / 1000 : ℝ) * (3260 / 10000) * (1834 / 100000) ≤ 48 / 10000 by norm_num]
  -- Bound `∫ g_dom ∂stdGauss ≤ 55049 / 100000` in ALL THREE CASES `|B| ∈ {0, 1, 2}`!
  have hdom_le : ∫ z, g_dom z ∂stdGauss ≤ 55049 / 100000 := by
    have hcard_cases : B.card = 0 ∨ B.card = 1 ∨ B.card = 2 := by omega
    rcases hcard_cases with h0 | h1 | h2
    · -- Case `|B| = 0`: `rem = 1`, `∫ g_dom = 1 / √(1 + 23/10) = 1 / √3.3 ≤ 55049/100000`!
      rw [Finset.card_eq_zero] at h0
      have hrem1 : rem = 1 := by simp [h0] at hsum_BS; exact hsum_BS
      have hgd : g_dom = fun z => Real.exp (-(lam / 2) * z ^ 2) * Real.cos (0 * z) := by
        funext z; simp [g_dom, h0, hrem1]
      rw [hgd, integral_exp_neg_quad_mul_cos_stdGauss (by positivity : 0 ≤ lam / 2) 0]
      have hzero : -(0 ^ 2 / (2 * (1 + 2 * (lam / 2)))) = 0 := by ring
      rw [hzero, Real.exp_zero, mul_one, show 1 + 2 * (lam / 2) = 33 / 10 by dsimp only [lam]; ring]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
      have hsq : (1 : ℝ) ^ 2 ≤ ((55049 / 100000 : ℝ) * Real.sqrt (33 / 10)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg (33 / 10 : ℝ)]
    · -- Case `|B| = 1`: `B = {a}`, `rem = 1 - u a²`, reduce to `case_b1_bound`!
      obtain ⟨j1, hj1⟩ := Finset.card_eq_one.mp h1
      have hj1_mem : j1 ∈ B := by rw [hj1]; exact Finset.mem_singleton_self j1
      have htau_lt : tau < |u j1| := (Finset.mem_filter.mp hj1_mem).2
      have ha2_ge : tau ^ 2 ≤ u j1 ^ 2 := by
        rw [← sq_abs (u j1)]; exact pow_le_pow_left₀ htau.le htau_lt.le 2
      have ha2_eq : u j1 ^ 2 + rem = 1 := by simpa [hj1] using hsum_BS
      have hgd : g_dom = fun z => Real.cos (Real.sqrt (lam / 2) * u j1 * z) ^ 2 *
          Real.exp (-(lam / 2 * rem) * z ^ 2) := by
        funext z; simp only [g_dom, hj1, Finset.prod_singleton]; congr 3; ring
      rw [hgd, integral_cos_sq_mul_exp_stdGauss hlam hrem_nn]
      set d : ℝ := 1 + lam * rem
      have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith [mul_nonneg hlam.le hrem_nn]
      have hd_le : d ≤ 1 + lam * (1 - tau ^ 2) := by dsimp only [d]; nlinarith
      let t : ℝ := 1 / d
      have ht_lo : 79 / 200 ≤ t := by
        dsimp only [t]; rw [le_div_iff₀ (by linarith)]
        have hnum : 1 + lam * (1 - tau ^ 2) ≤ 200 / 79 := by dsimp only [lam, tau]; norm_num
        have hd_le2 : d ≤ 200 / 79 := hd_le.trans hnum
        linarith
      have ht_hi : t ≤ 1 := div_le_one_of_le₀ hd_ge1 (by linarith)
      have hrew : (1 / Real.sqrt d) * (1 / 2 + 1 / 2 * Real.exp (-(lam * u j1 ^ 2 / d))) =
          Real.sqrt t * (1 / 2 + 1 / 2 * Real.exp (1 - (33 / 10 : ℝ) * t)) := by
        have hs : 1 / Real.sqrt d = Real.sqrt t := by
          dsimp only [t]; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
        have hexp_eq : -(lam * u j1 ^ 2 / d) = 1 - (33 / 10 : ℝ) * t := by
          dsimp only [t, d, lam]; field_simp [show (1 + 23 / 10 * rem : ℝ) ≠ 0 by linarith]; linarith
        rw [hs, hexp_eq]
      rw [hrew]
      exact case_b1_bound ht_lo ht_hi
    · -- Case `|B| = 2`: `B = {j1, j2}`, reduce via `exp_pair_convex_le` to `case_b2_bound`!
      obtain ⟨j1, j2, hne, hB_eq⟩ := Finset.card_eq_two.mp h2
      have hj1_mem : j1 ∈ B := by rw [hB_eq]; simp
      have hj2_mem : j2 ∈ B := by rw [hB_eq]; simp
      have ha_ge : tau ≤ |u j1| := (Finset.mem_filter.mp hj1_mem).2.le
      have hb_ge : tau ≤ |u j2| := (Finset.mem_filter.mp hj2_mem).2.le
      have ha2_ge : tau ^ 2 ≤ u j1 ^ 2 := by rw [← sq_abs (u j1)]; exact pow_le_pow_left₀ htau.le ha_ge 2
      have hb2_ge : tau ^ 2 ≤ u j2 ^ 2 := by rw [← sq_abs (u j2)]; exact pow_le_pow_left₀ htau.le hb_ge 2
      have hsum_ab : u j1 ^ 2 + u j2 ^ 2 + rem = 1 := by
        simpa [hB_eq, Finset.sum_pair hne] using hsum_BS
      -- Use `|u j1|` and `|u j2|` by evenness of `cos`!
      have hgd : g_dom = fun z =>
          Real.cos (Real.sqrt (lam / 2) * |u j1| * z) ^ 2 *
          Real.cos (Real.sqrt (lam / 2) * |u j2| * z) ^ 2 *
          Real.exp (-(lam / 2 * rem) * z ^ 2) := by
        funext z
        simp only [g_dom, hB_eq, Finset.prod_pair hne]
        have hc : ∀ x : ℝ, Real.cos (Real.sqrt (lam / 2) * z * x) ^ 2 =
            Real.cos (Real.sqrt (lam / 2) * |x| * z) ^ 2 := fun x => by
          rcases le_or_gt 0 x with h | h
          · rw [abs_of_nonneg h]; congr 2; ring
          · rw [abs_of_neg h, show Real.sqrt (lam / 2) * -x * z = -(Real.sqrt (lam / 2) * z * x) by ring,
              Real.cos_neg]
        rw [hc (u j1), hc (u j2)]
      rw [hgd, integral_cos_sq_two_mul_exp_stdGauss hlam hrem_nn]
      set d : ℝ := 1 + lam * rem
      have hd_pos : 0 < d := by dsimp only [d]; linarith [mul_nonneg hlam.le hrem_nn]
      have hd_ge1 : 1 ≤ d := by dsimp only [d]; linarith [mul_nonneg hlam.le hrem_nn]
      set s : ℝ := u j1 ^ 2 + u j2 ^ 2
      have hs_eq : s = 1 - rem := by dsimp only [s]; linarith
      have hd_le : d ≤ 1 + lam * (1 - 2 * tau ^ 2) := by dsimp only [d]; nlinarith
      let t : ℝ := 1 / d
      have ht_lo : 57 / 100 ≤ t := by
        dsimp only [t]; rw [le_div_iff₀ hd_pos]
        have hnum : 1 + lam * (1 - 2 * tau ^ 2) ≤ 100 / 57 := by dsimp only [lam, tau]; norm_num
        have hd_le2 : d ≤ 100 / 57 := hd_le.trans hnum
        linarith
      have ht_hi : t ≤ 1 := div_le_one_of_le₀ hd_ge1 hd_pos.le
      -- Apply the 3 elementary bounds:
      -- (1) `exp(-lam*(|u j1| - |u j2|)² / d) ≤ 1`
      have hdiff_le : Real.exp (-(lam * (|u j1| - |u j2|) ^ 2 / d)) ≤ 1 := by
        have hnn : 0 ≤ lam * (|u j1| - |u j2|) ^ 2 / d := by positivity
        exact Real.exp_le_one_iff.mpr (by linarith)
      -- (2) `exp(-lam*|u j1|²/d) + exp(-lam*|u j2|²/d) ≤ exp(-lam*tau²/d) + exp(-lam*(s - tau²)/d)`
      have hpair_le : Real.exp (-(lam * |u j1| ^ 2 / d)) + Real.exp (-(lam * |u j2| ^ 2 / d)) ≤
          Real.exp (-(lam * tau ^ 2 / d)) + Real.exp (-(lam * (s - tau ^ 2) / d)) := by
        have h := exp_pair_convex_le (c := lam / d) (t2 := tau ^ 2) (u := |u j1| ^ 2) (v := |u j2| ^ 2)
          (div_nonneg hlam.le hd_pos.le) (by simpa [sq_abs] using ha2_ge) (by simpa [sq_abs] using hb2_ge)
        have hsum_abs : |u j1| ^ 2 + |u j2| ^ 2 = s := by simp [sq_abs, s]
        rw [hsum_abs] at h
        convert h using 2 <;> congr 1 <;> ring
      -- (3) `(|u j1| + |u j2|)² = s + 2 |u j1| |u j2| ≥ s + 2 tau²`
      have hsum_sq_ge : s + 2 * tau ^ 2 ≤ (|u j1| + |u j2|) ^ 2 := by
        have hab_tau : tau ^ 2 ≤ |u j1| * |u j2| := by
          rw [sq]; exact mul_le_mul ha_ge hb_ge htau.le (abs_nonneg _)
        have : (|u j1| + |u j2|) ^ 2 = s + 2 * (|u j1| * |u j2|) := by
          dsimp only [s]; rw [add_sq, sq_abs, sq_abs]; ring
        linarith
      have hplus_le : Real.exp (-(lam * (|u j1| + |u j2|) ^ 2 / d)) ≤
          Real.exp (-(lam * (s + 2 * tau ^ 2) / d)) := by
        apply Real.exp_le_exp.mpr
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_sq_ge hlam.le) hd_pos.le
        linarith
      have hsqrt_t : 1 / Real.sqrt d = Real.sqrt t := by
        dsimp only [t]; rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one]
      have he1 : -(lam * tau ^ 2 / d) = -((23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2) * t := by
        dsimp only [t, lam, tau]; ring
      have he2 : -(lam * (s - tau ^ 2) / d) = 1 - (33 / 10 - (23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2) * t := by
        dsimp only [t, d, lam, tau]; field_simp [hd_pos.ne']; linarith [hs_eq]
      have he3 : -(lam * (s + 2 * tau ^ 2) / d) = 1 - (33 / 10 + 2 * ((23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2)) * t := by
        dsimp only [t, d, lam, tau]; field_simp [hd_pos.ne']; linarith [hs_eq]
      calc (1 / Real.sqrt d) * (1 / 4 + 1 / 4 * Real.exp (-(lam * |u j1| ^ 2 / d))
            + 1 / 4 * Real.exp (-(lam * |u j2| ^ 2 / d))
            + 1 / 8 * Real.exp (-(lam * (|u j1| + |u j2|) ^ 2 / d))
            + 1 / 8 * Real.exp (-(lam * (|u j1| - |u j2|) ^ 2 / d)))
          ≤ Real.sqrt t * (3 / 8 + 1 / 4 * Real.exp (-((23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2) * t)
            + 1 / 4 * Real.exp (1 - (33 / 10 - (23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2) * t)
            + 1 / 8 * Real.exp (1 - (33 / 10 + 2 * ((23 / 10 : ℝ) * (58 / 100 : ℝ) ^ 2)) * t)) := by
              rw [hsqrt_t]
              apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
              rw [← he1, ← he2, ← he3]
              linarith
        _ ≤ 55049 / 100000 := case_b2_bound ht_lo ht_hi
  change ∫ z, g_full z ∂stdGauss ≤ 5553 / 10000
  linarith

/-! ### 5. Sharp `n = 256` Integer Lower Tail (`S_proj = 2.25×`) & Modular Soundness -/

/-- Numerical Chernoff constant: `exp((23/10) * (2687/100)) * (5553/10000)^256 ≤ (94/100) * 2^{-128}`. -/
private theorem chernoff_256_const_le :
    Real.exp ((23 / 10 : ℝ) * (2687 / 100)) * (5553 / 10000 : ℝ) ^ 256 ≤
      (94 / 100 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  -- 256-th root reduction: `exp(61801/256000) * (5553/10000) * √2 ≤ (94/100)^{1/256}`?
  -- Even simpler: show `exp(61801/256000) * (5553/10000) * √2 ≤ 99974/100000`, then `(99974/100000)^256 ≤ 94/100`!
  have hx : (61801 / 256000 : ℝ) ≤ 1 := by norm_num
  have heb := Real.exp_bound (x := (61801 / 256000 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hexp_q : Real.exp (61801 / 256000 : ℝ) ≤ 127305 / 100000 := by
    have hle := (abs_sub_le_iff.mp heb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
    norm_num at hle
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 141422 / 100000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbase : Real.exp (61801 / 256000 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤ 99975 / 100000 := by
    have h1 : Real.exp (61801 / 256000 : ℝ) * (5553 / 10000 : ℝ) ≤ (127305 / 100000) * (5553 / 10000) :=
      mul_le_mul_of_nonneg_right hexp_q (by norm_num)
    have h2 : Real.exp (61801 / 256000 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤
        (127305 / 100000) * (5553 / 10000) * (141422 / 100000) :=
      mul_le_mul h1 hsqrt2 (Real.sqrt_nonneg _) (by norm_num)
    linarith [show (127305 / 100000 : ℝ) * (5553 / 10000) * (141422 / 100000) ≤ 99975 / 100000 by norm_num]
  have hpow256 : (Real.exp (61801 / 256000 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 ≤
      (99975 / 100000 : ℝ) ^ 256 :=
    pow_le_pow_left₀ (by positivity) hbase 256
  have hlhs_eq : (Real.exp (61801 / 256000 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 =
      Real.exp ((23 / 10 : ℝ) * (2687 / 100)) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : ((256 : ℕ) : ℝ) * (61801 / 256000 : ℝ) = (23 / 10 : ℝ) * (2687 / 100) := by norm_num
    have h2 : Real.sqrt 2 ^ 256 = (2 : ℝ) ^ 128 := by
      rw [show (256 : ℕ) = 2 * 128 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
  have hrhs_num : (99975 / 100000 : ℝ) ^ 256 ≤ 94 / 100 := by
    -- `(99975/100000)^256 = ((3999/4000)^16)^16 ≤ (99601/100000)^16 ≤ 94/100`
    have h16 : (99975 / 100000 : ℝ) ^ 16 ≤ 99601 / 100000 := by norm_num
    have h256 : ((99975 / 100000 : ℝ) ^ 16) ^ 16 ≤ (99601 / 100000 : ℝ) ^ 16 :=
      pow_le_pow_left₀ (by positivity) h16 16
    have h16b : (99601 / 100000 : ℝ) ^ 16 ≤ 94 / 100 := by norm_num
    rw [show (256 : ℕ) = 16 * 16 by rfl, pow_mul]
    linarith
  rw [hlhs_eq] at hpow256
  have hmul := hpow256.trans hrhs_num
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ := by norm_num
  rw [hinv]
  calc Real.exp ((23 / 10 : ℝ) * (2687 / 100)) * (5553 / 10000 : ℝ) ^ 256
      = (Real.exp ((23 / 10 : ℝ) * (2687 / 100)) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128) *
          ((2 : ℝ) ^ 128)⁻¹ := by field_simp [hpos2.ne']
    _ ≤ (94 / 100 : ℝ) * ((2 : ℝ) ^ 128)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)

/-- Helper: `projCoord J w i` is `AEMeasurable` for any `IsChiMatrix`. -/
theorem aemeasurable_projCoord {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (w : Fin m → ℤ) (i : Fin n) :
    AEMeasurable (projCoord J w i) μ := by
  have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
        fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
    rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
  have hEq : projCoord J w i = fun ω => ⌊rowInner J w i ω⌋ := funext fun ω => by
    simp [projCoord, rowInner]
  rw [hEq]; exact hfloorMeas.comp_aemeasurable (hJ.aemeasurable_rowInner w i)

/-- **Theorem 1 (Sharp `n = 256` CLT-free Integer Lower Tail, 0 axioms):**
For EVERY width `m ≥ 1`, EVERY `J ← Bin₁^{256 × m}` (`IsChiMatrix J μ`), and EVERY nonzero
`w : Fin m → ℤ`:
`μ.real {ω | sqNorm (proj J w ω) ≤ (2687 / 100) * sqNorm w} ≤ (94 / 100) * 2^{-128}`. -/
theorem bin1_256_integer_lower_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {J : Ω → Matrix (Fin 256) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | sqNorm (proj J w ω) ≤ (2687 / 100 : ℝ) * sqNorm w} ≤
      (94 / 100 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  set lam : ℝ := 23 / 10
  let g : ℤ → ℝ := fun z => Real.exp (-lam * ((z : ℝ) / l2Norm w) ^ 2)
  let Z : Fin 256 → Ω → ℝ := fun i ω => g (projCoord J w i ω)
  have hZ_ind : iIndepFun Z μ :=
    (hJ.iIndepFun_projCoord w).comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hZ_ae : ∀ i, AEMeasurable (Z i) μ := fun i =>
    (Measurable.of_discrete (f := g)).comp_aemeasurable (aemeasurable_projCoord hJ w i)
  have hZ_le1 : ∀ i ω, Z i ω ≤ 1 := fun i ω =>
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((projCoord J w i ω : ℝ) / l2Norm w)])
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => (Real.exp_pos _).le
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    exact Finset.prod_le_one (fun i _ => hZ_nn i ω) (fun i _ => hZ_le1 i ω)
  have hprod_eq : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ = ∏ i : Fin 256, ∫ ω, Z i ω ∂μ :=
    hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)
  have hrow_le : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5553 / 10000 := by
    intro i
    have heq : Z i = fun ω => Real.exp (-lam * (∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ^ 2) := by
      funext ω
      simp only [Z, g, projCoord, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
        Finset.sum_div, u]
      congr 3; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact chi_row_laplace_le_5553 hJ u hu i
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5553 / 10000 : ℝ) ^ 256 := by
    rw [hprod_eq]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5553 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_le i)
      _ = (5553 / 10000 : ℝ) ^ 256 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Markov on `∏_i Z i ω = exp(-lam * sqNorm (proj J w ω) / sqNorm w)`:
  have hsub : {ω | sqNorm (proj J w ω) ≤ (2687 / 100 : ℝ) * sqNorm w} ⊆
      {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hprod_exp : ∏ i : Fin 256, Z i ω = Real.exp (-lam * (sqNorm (proj J w ω) / sqNorm w)) := by
      simp only [Z, g, ← Real.exp_sum, sqNorm, div_pow, l2Norm_sq, ← Finset.sum_div,
        ← Finset.mul_sum, projCoord]
    rw [hprod_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : sqNorm (proj J w ω) / sqNorm w ≤ 2687 / 100 := (div_le_iff₀ hsq_pos).mpr hω
    dsimp only [lam]; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int (Real.exp (-lam * (2687 / 100 : ℝ)))
  have hprob : μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} ≤
      Real.exp (lam * (2687 / 100 : ℝ)) * (5553 / 10000 : ℝ) ^ 256 := by
    have hmul1 : Real.exp (-lam * (2687 / 100 : ℝ)) * Real.exp (lam * (2687 / 100 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiv : μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} ≤
        (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * (2687 / 100 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * (2687 / 100 : ℝ))).le
      have h2 : Real.exp (-lam * (2687 / 100 : ℝ)) *
          μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} *
          Real.exp (lam * (2687 / 100 : ℝ)) =
          μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by
        calc _ = (Real.exp (-lam * (2687 / 100 : ℝ)) * Real.exp (lam * (2687 / 100 : ℝ))) *
              μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by ring
          _ = _ := by rw [hmul1, one_mul]
      linarith
    calc μ.real {ω | Real.exp (-lam * (2687 / 100 : ℝ)) ≤ ∏ i : Fin 256, Z i ω}
        ≤ (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * (2687 / 100 : ℝ)) := hdiv
      _ ≤ (5553 / 10000 : ℝ) ^ 256 * Real.exp (lam * (2687 / 100 : ℝ)) :=
          mul_le_mul_of_nonneg_right hE_le (Real.exp_pos _).le
      _ = Real.exp (lam * (2687 / 100 : ℝ)) * (5553 / 10000 : ℝ) ^ 256 := mul_comm _ _
  exact (measureReal_mono hsub).trans (hprob.trans chernoff_256_const_le)

/-- Extraction slack arithmetic: `√(136 / (2687/100)) < 225 / 100` (`BIN1_EXTRACTION_FACTOR = 2.25`). -/
theorem bin1_extraction_factor_lt_225 :
    Real.sqrt (136 / (2687 / 100 : ℝ)) < 225 / 100 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Elementary Binomial(256, 1/2) upper tail via `9^{count}` Markov (0 Hoeffding, pure `norm_num`!):
if 256 independent indicators each fire with probability `≤ 1/2`, then
`Pr[#{i | I_i = 1} ≥ 232] ≤ 5^256 / 9^232 ≤ (1 / 2) * 2^{-128}`. -/
theorem binom_256_half_ge_232_le_half {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin 256 → Ω → ℤ}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, AEMeasurable (X i) μ)
    (P : ℤ → Prop) [DecidablePred P]
    (hrow : ∀ i : Fin 256, μ.real {ω | P (X i ω)} ≤ 1 / 2) :
    μ.real {ω | (232 : ℝ) ≤ ∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0} ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  let g : ℤ → ℝ := fun z => if P z then 9 else 1
  let Z : Fin 256 → Ω → ℝ := fun i ω => g (X i ω)
  have hZ_ind : iIndepFun Z μ := hInd.comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hZ_ae : ∀ i, AEMeasurable (Z i) μ := fun i =>
    (Measurable.of_discrete (f := g)).comp_aemeasurable (hMeas i)
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_le9 : ∀ i ω, Z i ω ≤ 9 := fun i ω => by dsimp only [Z, g]; split_ifs <;> norm_num
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const ((9 : ℝ) ^ 256))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    calc ∏ i : Fin 256, Z i ω ≤ ∏ _i : Fin 256, (9 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hZ_nn i ω) (fun i _ => hZ_le9 i ω)
      _ = (9 : ℝ) ^ 256 := by simp
  have hrow_E : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5 := by
    intro i
    have hS_meas : NullMeasurableSet {ω | P (X i ω)} μ :=
      (hMeas i).nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {z | P z}))
    have hrew : Z i = fun ω => (1 : ℝ) + Set.indicator {ω | P (X i ω)} (fun _ => (8 : ℝ)) ω := by
      funext ω; dsimp only [Z, g]; by_cases h : P (X i ω)
      · simp [h]; norm_num
      · simp [h]
    rw [hrew, integral_add (integrable_const 1) ((integrable_const 8).indicator₀ hS_meas),
      integral_const, integral_indicator₀ hS_meas, setIntegral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith [hrow i]
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5 : ℝ) ^ 256 := by
    rw [hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_E i)
      _ = (5 : ℝ) ^ 256 := by simp
  have hsub : {ω | (232 : ℝ) ≤ ∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0} ⊆
      {ω | (9 : ℝ) ^ 232 ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    let hit : Finset (Fin 256) := Finset.univ.filter fun i => P (X i ω)
    have hcard : 232 ≤ hit.card := by
      have hsum : (∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0) = (hit.card : ℝ) := by
        simp [hit]
      rw [hsum] at hω
      exact_mod_cast hω
    have hprod_eq : ∏ i : Fin 256, Z i ω = (9 : ℝ) ^ hit.card := by
      have hsplit : ∏ i : Fin 256, Z i ω = (∏ i ∈ hit, Z i ω) * (∏ i ∈ hitᶜ, Z i ω) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hsplit]
      have h1 : ∏ i ∈ hit, Z i ω = (9 : ℝ) ^ hit.card := by
        have : ∀ i ∈ hit, Z i ω = 9 := fun i hi => by
          dsimp only [Z, g]; rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      have h2 : ∏ i ∈ hitᶜ, Z i ω = 1 := by
        have : ∀ i ∈ hitᶜ, Z i ω = 1 := fun i hi => by
          have hnot : ¬P (X i ω) := by
            intro hp; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          dsimp only [Z, g]; rw [if_neg hnot]
        rw [Finset.prod_congr rfl this, Finset.prod_const_one]
      rw [h1, h2, mul_one]
    rw [hprod_eq]
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int ((9 : ℝ) ^ 232)
  have hprob : μ.real {ω | (9 : ℝ) ^ 232 ≤ ∏ i : Fin 256, Z i ω} ≤ (5 : ℝ) ^ 256 / (9 : ℝ) ^ 232 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 232), mul_comm]
    exact hmarkov.trans hE_le
  have hnum : (5 : ℝ) ^ 256 / (9 : ℝ) ^ 232 ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    rw [show (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 136)⁻¹ by norm_num,
      div_le_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 232),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 136)]
    have h8 : (5 : ℝ) ^ 32 * (2 : ℝ) ^ 17 ≤ (9 : ℝ) ^ 29 := by norm_num
    have hpow := pow_le_pow_left₀ (by positivity) h8 8
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
    linarith [show (5 : ℝ) ^ (32 * 8) = (5 : ℝ) ^ 256 by norm_num,
      show (2 : ℝ) ^ (17 * 8) = (2 : ℝ) ^ 136 by norm_num,
      show (9 : ℝ) ^ (29 * 8) = (9 : ℝ) ^ 232 by norm_num]
  exact (measureReal_mono hsub).trans (hprob.trans (hnum.trans (by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by positivity
    linarith)))

theorem binom_256_half_ge_232_le_256th {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin 256 → Ω → ℤ}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, AEMeasurable (X i) μ)
    (P : ℤ → Prop) [DecidablePred P]
    (hrow : ∀ i : Fin 256, μ.real {ω | P (X i ω)} ≤ 1 / 2) :
    μ.real {ω | (232 : ℝ) ≤ ∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0} ≤
      (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  let g : ℤ → ℝ := fun z => if P z then 9 else 1
  let Z : Fin 256 → Ω → ℝ := fun i ω => g (X i ω)
  have hZ_ind : iIndepFun Z μ := hInd.comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hZ_ae : ∀ i, AEMeasurable (Z i) μ := fun i =>
    (Measurable.of_discrete (f := g)).comp_aemeasurable (hMeas i)
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_le9 : ∀ i ω, Z i ω ≤ 9 := fun i ω => by dsimp only [Z, g]; split_ifs <;> norm_num
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const ((9 : ℝ) ^ 256))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    calc ∏ i : Fin 256, Z i ω ≤ ∏ _i : Fin 256, (9 : ℝ) :=
          Finset.prod_le_prod (fun i _ => hZ_nn i ω) (fun i _ => hZ_le9 i ω)
      _ = (9 : ℝ) ^ 256 := by simp
  have hrow_E : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5 := by
    intro i
    have hS_meas : NullMeasurableSet {ω | P (X i ω)} μ :=
      (hMeas i).nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := {z | P z}))
    have hrew : Z i = fun ω => (1 : ℝ) + Set.indicator {ω | P (X i ω)} (fun _ => (8 : ℝ)) ω := by
      funext ω; dsimp only [Z, g]; by_cases h : P (X i ω)
      · simp [h]; norm_num
      · simp [h]
    rw [hrew, integral_add (integrable_const 1) ((integrable_const 8).indicator₀ hS_meas),
      integral_const, integral_indicator₀ hS_meas, setIntegral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    linarith [hrow i]
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5 : ℝ) ^ 256 := by
    rw [hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_E i)
      _ = (5 : ℝ) ^ 256 := by simp
  have hsub : {ω | (232 : ℝ) ≤ ∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0} ⊆
      {ω | (9 : ℝ) ^ 232 ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    let hit : Finset (Fin 256) := Finset.univ.filter fun i => P (X i ω)
    have hcard : 232 ≤ hit.card := by
      have hsum : (∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0) = (hit.card : ℝ) := by
        simp [hit]
      rw [hsum] at hω
      exact_mod_cast hω
    have hprod_eq : ∏ i : Fin 256, Z i ω = (9 : ℝ) ^ hit.card := by
      have hsplit : ∏ i : Fin 256, Z i ω = (∏ i ∈ hit, Z i ω) * (∏ i ∈ hitᶜ, Z i ω) := by
        rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
      rw [hsplit]
      have h1 : ∏ i ∈ hit, Z i ω = (9 : ℝ) ^ hit.card := by
        have : ∀ i ∈ hit, Z i ω = 9 := fun i hi => by
          dsimp only [Z, g]; rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [Finset.prod_congr rfl this, Finset.prod_const]
      have h2 : ∏ i ∈ hitᶜ, Z i ω = 1 := by
        have : ∀ i ∈ hitᶜ, Z i ω = 1 := fun i hi => by
          have hnot : ¬P (X i ω) := by
            intro hp; exact (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
          dsimp only [Z, g]; rw [if_neg hnot]
        rw [Finset.prod_congr rfl this, Finset.prod_const_one]
      rw [h1, h2, mul_one]
    rw [hprod_eq]
    exact pow_le_pow_right₀ (by norm_num) hcard
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int ((9 : ℝ) ^ 232)
  have hprob : μ.real {ω | (9 : ℝ) ^ 232 ≤ ∏ i : Fin 256, Z i ω} ≤ (5 : ℝ) ^ 256 / (9 : ℝ) ^ 232 := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 232), mul_comm]
    exact hmarkov.trans hE_le
  have hnum : (5 : ℝ) ^ 256 / (9 : ℝ) ^ 232 ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    rw [show (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 136)⁻¹ by norm_num,
      div_le_iff₀ (by positivity : (0 : ℝ) < (9 : ℝ) ^ 232),
      ← div_eq_inv_mul, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 136)]
    have h8 : (5 : ℝ) ^ 32 * (2 : ℝ) ^ 17 ≤ (9 : ℝ) ^ 29 := by norm_num
    have hpow := pow_le_pow_left₀ (by positivity) h8 8
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at hpow
    linarith [show (5 : ℝ) ^ (32 * 8) = (5 : ℝ) ^ 256 by norm_num,
      show (2 : ℝ) ^ (17 * 8) = (2 : ℝ) ^ 136 by norm_num,
      show (9 : ℝ) ^ (29 * 8) = (9 : ℝ) ^ 232 by norm_num]
  exact (measureReal_mono hsub).trans (hprob.trans hnum)

theorem binom_256_half_ge_232_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin 256 → Ω → ℤ}
    (hInd : iIndepFun X μ) (hMeas : ∀ i, AEMeasurable (X i) μ)
    (P : ℤ → Prop) [DecidablePred P]
    (hrow : ∀ i : Fin 256, μ.real {ω | P (X i ω)} ≤ 1 / 2) :
    μ.real {ω | (232 : ℝ) ≤ ∑ i : Fin 256, if P (X i ω) then (1 : ℝ) else 0} ≤
      (2 : ℝ) ^ (-(128 : ℤ)) :=
  (binom_256_half_ge_232_le_half hInd hMeas P hrow).trans (by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by positivity
    linarith)

/-- **Theorem 2 (Sharp `n = 256` CLT-free Modular Soundness, 0 axioms):**
For EVERY modulus `q > 0` (odd or even!), EVERY `m ≥ 1`, EVERY `J ← Bin₁^{256 × m}`
(`IsChiMatrix J μ`), EVERY `0 < θ ≤ q / 1024`, and EVERY balanced `w ∈ [-q/2, q/2]^m`
with `θ ≤ ‖w‖₂`:
`μ.real {ω | projModL2Norm J w q ω ≤ √(2687 / 100) * θ} ≤ 2^{-128}`. -/
theorem bin1_256_modq_soundness {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q)
    {J : Ω → Matrix (Fin 256) (Fin m) ℤ} (hJ : IsChiMatrix J μ)
    {w : Fin m → ℤ} {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 1024)
    (hw_bal : ∀ j : Fin m, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2))
    (hwθ : θ ≤ l2Norm w) :
    μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (2687 / 100 : ℝ) * θ} ≤
      (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw_ne : w ≠ 0 := by
    intro h0; have : l2Norm w = 0 := by rw [h0, l2Norm, sqNorm]; simp
    linarith
  let c : ℝ := (105 / 100 : ℝ) * θ
  have hc_pos : 0 < c := by positivity
  -- Helper: any per-row `≤ 1/2` bound at threshold `c = 1.05 θ` lifts to `≤ 2^{-128}` via `9^{count}`!
  -- Why? If `‖Jw mod q‖₂ ≤ √26.87 θ`, at most 24 rows can have `|row| > 1.05 θ` (since `25 * 1.05² = 27.5625 > 26.87`),
  -- so at least `256 - 24 = 232` rows satisfy `|row| ≤ 1.05 θ`!
  have hlift : (∀ i : Fin 256, μ.real {ω | |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c} ≤ 1 / 2) →
      μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (2687 / 100 : ℝ) * θ} ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro hrow
    have hsub : {ω | projModL2Norm J w q ω ≤ Real.sqrt (2687 / 100 : ℝ) * θ} ⊆
        {ω | (232 : ℝ) ≤ ∑ i : Fin 256,
          if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, projModL2Norm] at hω ⊢
      have hsq : ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 ≤ (2687 / 100 : ℝ) * θ ^ 2 := by
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hω 2
        rw [l2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num)] at h2
        simpa [sqNorm, projCoord] using h2
      by_contra hlt
      push Not at hlt
      have hgt24 : (24 : ℝ) < ∑ i : Fin 256,
          if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1 := by
        have htot : (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
            (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 256 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin 256,
              (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
              (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 1 := fun i => by
            split_ifs <;> norm_num
          simp [h1]
        linarith
      -- Since the sum of `{0, 1}` indicators is an integer `> 24`, it is `≥ 25`!
      let bad : Finset (Fin 256) := Finset.univ.filter fun i => ¬(|(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c)
      have hbad_eq : (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) =
          (bad.card : ℝ) := by
        have : ∀ i : Fin 256, (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else (1 : ℝ)) =
            if ¬(|(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c) then (1 : ℝ) else 0 := fun i => by
          split_ifs <;> rfl
        simp [this, bad]
      rw [hbad_eq] at hgt24
      have hbad_nat : 25 ≤ bad.card := by
        have : (24 : ℕ) < bad.card := by exact_mod_cast hgt24
        omega
      have hlow : (25 : ℝ) * c ^ 2 ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 := by
        calc (25 : ℝ) * c ^ 2 ≤ (bad.card : ℝ) * c ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_nat) (sq_nonneg _)
          _ = ∑ _i ∈ bad, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ bad, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hci : c < |(centeredMod q (projCoord J w i ω) : ℝ)| := not_le.mp (Finset.mem_filter.mp hi).2
              rw [← sq_abs (centeredMod q (projCoord J w i ω) : ℝ)]
              exact pow_le_pow_left₀ hc_pos.le hci.le 2
          _ ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hc2 : (25 : ℝ) * c ^ 2 = (275625 / 10000 : ℝ) * θ ^ 2 := by dsimp only [c]; ring
      nlinarith [sq_pos_of_pos hθ]
    have hbin := binom_256_half_ge_232_le (hJ.iIndepFun_projCoord w) (aemeasurable_projCoord hJ w)
      (fun z => |(centeredMod q z : ℝ)| ≤ c) hrow
    exact (measureReal_mono hsub).trans hbin
  -- Three regimes:
  by_cases hR1 : ∃ j : Fin m, 2 * c < |(w j : ℝ)|
  · -- Regime 1 (Peaked): `chi_peaked_perRow_le_half` gives per-row `≤ 1/2`!
    obtain ⟨j0, hj0⟩ := hR1
    refine hlift fun i => ?_
    have hw_j0 : |(w j0 : ℝ)| ≤ (q : ℝ) / 2 := abs_le.mpr ⟨by linarith [(hw_bal j0).1], (hw_bal j0).2⟩
    exact chi_peaked_perRow_le_half hq hJ w i j0 hw_j0 hj0
  · push Not at hR1
    by_cases hR2 : (q : ℝ) / 64 < l2Norm w
    · -- Regime 2 (Dense large norm): `chi_row_fejer_bound_sharp` with `L = 128` gives per-row `≤ 1/2`!
      refine hlift fun i => ?_
      have hinf : ∀ j : Fin m, Real.pi * (128 : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
        intro j
        have h1 : |(w j : ℝ)| ≤ 2 * c := hR1 j
        have h2 : (128 : ℝ) * (2 * c) ≤ (q : ℝ) / 2 := by dsimp only [c]; linarith
        have h3 : Real.pi * (128 : ℝ) * |(w j : ℝ)| ≤ Real.pi * ((q : ℝ) / 2) := by
          nlinarith [Real.pi_pos]
        rw [div_le_iff₀ hqpos]; linarith
      have hsmall : Real.pi * (128 : ℝ) * c / (q : ℝ) < Real.pi / 2 := by
        have h2 : (128 : ℝ) * c < (q : ℝ) / 4 := by dsimp only [c]; linarith
        rw [div_lt_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hfejer := chi_row_fejer_bound_sharp (L := 128) (by norm_num) hq J hJ w i hc_pos.le hinf hsmall
      -- Bound `cos(π * 128 * c / q)² ≥ (9/10)² = 81/100` (since `π * 128 * c / q ≤ 0.132 π < 0.42`, `cos(0.42) > 0.91`)!
      have harg_le : Real.pi * (128 : ℝ) * c / (q : ℝ) ≤ 42 / 100 := by
        have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have hc_le : 128 * c ≤ (13125 / 100000 : ℝ) * (q : ℝ) := by dsimp only [c]; linarith
        rw [div_le_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have harg_nn : 0 ≤ Real.pi * (128 : ℝ) * c / (q : ℝ) := by positivity
      have hcos_ge : (9 / 10 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (128 : ℝ) * c / (q : ℝ))
        have hsq : (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ harg_nn harg_le 2
        linarith
      have hcos2_ge : (81 / 100 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hcos_ge 2
        linarith
      -- Bound Gaussian sum `∑_{u=1}^{127} exp(-a u²) ≤ (1/2) √(π / a)` where `a = π² ‖w‖² / q² > π² / 4096`!
      set a : ℝ := Real.pi ^ 2 * sqNorm w / (q : ℝ) ^ 2
      have ha_gt : Real.pi ^ 2 / 4096 < a := by
        have hsq_gt : ((q : ℝ) / 64) ^ 2 < sqNorm w := by
          rw [← l2Norm_sq]; exact pow_lt_pow_left₀ hR2 (by positivity) (by norm_num)
        dsimp only [a]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        nlinarith [show ((q : ℝ) / 64) ^ 2 = (q : ℝ) ^ 2 / 4096 by ring]
      have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
      have hsum_le := fejer_gaussian_sum_le ha_pos 128
      have hsum_eq : (∑ u ∈ Finset.Ico (1 : ℕ) 128,
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) =
          ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun u _ => by congr 1; dsimp only [a]; ring
      rw [hsum_eq] at hfejer
      have hsqrt_le : Real.sqrt (Real.pi / a) ≤ 37 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        have h1 : Real.pi / a ≤ 4096 / Real.pi := by
          rw [div_le_div_iff₀ ha_pos Real.pi_pos]
          have := mul_lt_mul_of_pos_right ha_gt (by norm_num : (0 : ℝ) < 4096)
          have h4096 : Real.pi ^ 2 / 4096 * 4096 = Real.pi ^ 2 := by ring
          linarith
        have h2 : 4096 / Real.pi ≤ 37 ^ 2 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        linarith
      have hnum_le : 1 + 2 * ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2)) ≤ 38 := by
        linarith [hsum_le, hsqrt_le]
      have hden_ge : (128 : ℝ) * (81 / 100) ≤ (128 : ℝ) * Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hcos2_ge (by norm_num)
      have hfrac_le : (1 + 2 * ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2))) /
          ((128 : ℝ) * Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact hfejer.trans hfrac_le
    · -- Regime 3 (Small norm `‖w‖₂ ≤ q / 64`): mod-q is inert except with probability `≤ 512 exp(-512) < 0.06 * 2^{-128}`!
      push Not at hR2
      have hwrap_row : ∀ i : Fin 256,
          μ.real {ω | (q : ℝ) / 2 < |(rowInner J w i ω)|} ≤ 2 * Real.exp (-512) := by
        intro i
        have hsg := n0_rowSubgaussian μ J hJ w i
        have hpos_v : (0 : ℝ) < sqNorm w := sqNorm_pos hw_ne
        have htail_pos := hsg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
        have htail_neg := hsg.neg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
        have hsub_abs : {ω | (q : ℝ) / 2 < |rowInner J w i ω|} ⊆
            {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} ∪ {ω | (q : ℝ) / 2 ≤ (-rowInner J w i) ω} := by
          intro ω hω; simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
          rcases lt_abs.mp hω with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * (((sqNorm w).toNNReal : ℝ≥0) : ℝ))) ≤ Real.exp (-512) := by
          have hcast : (((sqNorm w).toNNReal : ℝ≥0) : ℝ) = sqNorm w :=
            Real.coe_toNNReal _ (sqNorm_nonneg w)
          rw [hcast]
          have hsq_le : sqNorm w ≤ ((q : ℝ) / 64) ^ 2 := by
            rw [← l2Norm_sq]; exact pow_le_pow_left₀ (l2Norm_nonneg _) hR2 2
          apply Real.exp_le_exp.mpr
          have h1 : (512 : ℝ) * (2 * sqNorm w) ≤ ((q : ℝ) / 2) ^ 2 := by nlinarith
          have h2 : (512 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) :=
            (le_div_iff₀ (by positivity)).mpr h1
          have hneg : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by ring
          linarith
        have h1 : μ.real {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} ≤ Real.exp (-512) :=
          htail_pos.trans hexp_le
        have h2 : μ.real {ω | (q : ℝ) / 2 ≤ (-rowInner J w i) ω} ≤ Real.exp (-512) :=
          htail_neg.trans hexp_le
        exact (measureReal_mono hsub_abs).trans ((measureReal_union_le _ _).trans (by linarith))
      -- Split `{projModL2Norm ≤ √26.87 θ}` into `{no wrap ∧ sqNorm (Jw) ≤ 26.87 sqNorm w}` ∪ `⋃_i {row i wraps}`!
      let W : Set Ω := ⋃ i : Fin 256, {ω | (q : ℝ) / 2 < |rowInner J w i ω|}
      have hsub_tot : {ω | projModL2Norm J w q ω ≤ Real.sqrt (2687 / 100 : ℝ) * θ} ⊆
          {ω | sqNorm (proj J w ω) ≤ (2687 / 100 : ℝ) * sqNorm w} ∪ W := by
        intro ω hω
        by_cases hW : ω ∈ W
        · exact Or.inr hW
        · left
          simp only [Set.mem_setOf_eq, projModL2Norm] at hω ⊢
          have hnowrap : ∀ i : Fin 256, |(centeredMod q (proj J w ω i) : ℝ)| = |((proj J w ω i : ℤ) : ℝ)| := by
            intro i
            have hi : ¬((q : ℝ) / 2 < |rowInner J w i ω|) := fun hc =>
              hW (Set.mem_iUnion.mpr ⟨i, hc⟩)
            exact abs_centeredMod_eq_of_abs_le_half_q hq (le_of_not_gt hi)
          have hnorm_eq : l2Norm (fun i => centeredMod q (proj J w ω i)) = l2Norm (proj J w ω) := by
            simp only [l2Norm, sqNorm]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sq_abs, hnowrap i, sq_abs]
          rw [hnorm_eq] at hω
          have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hω 2
          rw [l2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num)] at h2
          have hθ2 : θ ^ 2 ≤ sqNorm w := by
            rw [← l2Norm_sq]; exact pow_le_pow_left₀ hθ.le hwθ 2
          nlinarith
      have hW_le : μ.real W ≤ 512 * Real.exp (-512) := by
        calc μ.real W ≤ ∑ i : Fin 256, μ.real {ω | (q : ℝ) / 2 < |rowInner J w i ω|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _i : Fin 256, (2 * Real.exp (-512)) := Finset.sum_le_sum fun i _ => hwrap_row i
          _ = 512 * Real.exp (-512) := by simp; ring
      have h512_tiny : 512 * Real.exp (-512) ≤ (6 / 100 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
        -- `exp(-512) = (exp(-4))^128 ≤ (1/50)^128`, so `512 * (1/50)^128 ≤ (6/100) * (1/2)^128`!
        have he4 : Real.exp (-4) ≤ 1 / 50 := by
          have ht := exp_neg_le_inv_taylor (x := (4 : ℝ)) (by norm_num) (by norm_num : 0 < 10)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
          norm_num at ht; linarith
        have he512 : Real.exp (-512) ≤ (1 / 50 : ℝ) ^ 128 := by
          rw [show (-512 : ℝ) = ((128 : ℕ) : ℝ) * (-4 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le he4 128
        have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = (1 / 2 : ℝ) ^ 128 := by
          rw [show (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ by norm_num, ← inv_pow, ← one_div]
        rw [hinv]
        have h50 : (512 : ℝ) * (1 / 50 : ℝ) ^ 128 ≤ (6 / 100 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
          have h25 : (512 : ℝ) ≤ (6 / 100 : ℝ) * (25 : ℝ) ^ 128 := by
            have h1 : (25 : ℝ) ^ 4 ≤ (25 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            linarith [show (512 : ℝ) ≤ (6 / 100 : ℝ) * (25 : ℝ) ^ 4 by norm_num]
          have hmul := mul_le_mul_of_nonneg_right h25 (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ 128)
          have hsimp : (6 / 100 : ℝ) * (25 : ℝ) ^ 128 * (1 / 50 : ℝ) ^ 128 = (6 / 100 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
            rw [mul_assoc, ← mul_pow]; norm_num
          linarith
        linarith [mul_le_mul_of_nonneg_left he512 (by norm_num : (0 : ℝ) ≤ 512)]
      have hint_low := bin1_256_integer_lower_tail hJ hw_ne
      calc μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (2687 / 100 : ℝ) * θ}
          ≤ μ.real ({ω | sqNorm (proj J w ω) ≤ (2687 / 100 : ℝ) * sqNorm w} ∪ W) := measureReal_mono hsub_tot
        _ ≤ μ.real {ω | sqNorm (proj J w ω) ≤ (2687 / 100 : ℝ) * sqNorm w} + μ.real W :=
            measureReal_union_le _ _
        _ ≤ (94 / 100 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) + (6 / 100 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) :=
            add_le_add hint_low (hW_le.trans h512_tiny)
        _ = (2 : ℝ) ^ (-(128 : ℤ)) := by ring

/-! ### 6. 128-Nonce Rejection-Sampling Union-Bound Soundness (`BIN1_MAX_NONCE = 127`, `t = 22`, `S_proj < 2.50×`) -/

/-- Exact Chernoff constant at `t = 22` for the 128-nonce union bound:
`exp((23/10) * 22) * (5553/10000)^256 ≤ (1/256) * 2^{-128}` (exact LHS ≈ `2^{-144.25}`). -/
private theorem chernoff_256_const_22_le :
    Real.exp ((23 / 10 : ℝ) * 22) * (5553 / 10000 : ℝ) ^ 256 ≤
      (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have heb := Real.exp_bound (x := (253 / 1280 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hexp_q : Real.exp (253 / 1280 : ℝ) ≤ 1219 / 1000 := by
    have hle := (abs_sub_le_iff.mp heb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
    norm_num at hle
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbase : Real.exp (253 / 1280 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤ 96 / 100 := by
    have h1 : Real.exp (253 / 1280 : ℝ) * (5553 / 10000 : ℝ) ≤ (1219 / 1000) * (5553 / 10000) :=
      mul_le_mul_of_nonneg_right hexp_q (by norm_num)
    have h2 : Real.exp (253 / 1280 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤
        (1219 / 1000) * (5553 / 10000) * (14143 / 10000) :=
      mul_le_mul h1 hsqrt2 (Real.sqrt_nonneg _) (by norm_num)
    linarith [show (1219 / 1000 : ℝ) * (5553 / 10000) * (14143 / 10000) ≤ 96 / 100 by norm_num]
  have hpow256 : (Real.exp (253 / 1280 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 ≤
      (96 / 100 : ℝ) ^ 256 :=
    pow_le_pow_left₀ (by positivity) hbase 256
  have hlhs_eq : (Real.exp (253 / 1280 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 =
      Real.exp ((23 / 10 : ℝ) * 22) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : ((256 : ℕ) : ℝ) * (253 / 1280 : ℝ) = (23 / 10 : ℝ) * 22 := by norm_num
    have h2 : Real.sqrt 2 ^ 256 = (2 : ℝ) ^ 128 := by
      rw [show (256 : ℕ) = 2 * 128 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
  have hrhs_num : (96 / 100 : ℝ) ^ 256 ≤ 1 / 256 := by
    have h16 : (96 / 100 : ℝ) ^ 16 ≤ 55 / 100 := by norm_num
    have h256 : ((96 / 100 : ℝ) ^ 16) ^ 16 ≤ (55 / 100 : ℝ) ^ 16 :=
      pow_le_pow_left₀ (by positivity) h16 16
    have h16b : (55 / 100 : ℝ) ^ 16 ≤ 1 / 256 := by norm_num
    rw [show (256 : ℕ) = 16 * 16 by rfl, pow_mul]
    linarith
  rw [hlhs_eq] at hpow256
  have hmul := hpow256.trans hrhs_num
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ := by norm_num
  rw [hinv]
  calc Real.exp ((23 / 10 : ℝ) * 22) * (5553 / 10000 : ℝ) ^ 256
      = (Real.exp ((23 / 10 : ℝ) * 22) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128) *
          ((2 : ℝ) ^ 128)⁻¹ := by field_simp [hpos2.ne']
    _ ≤ (1 / 256 : ℝ) * ((2 : ℝ) ^ 128)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)

/-- **Integer Lower Tail at `t = 22` (`≤ (1/256) * 2^{-128}`):**
For EVERY width `m ≥ 1`, EVERY `J ← Bin₁^{256 × m}`, and EVERY nonzero `w : Fin m → ℤ`:
`μ.real {ω | sqNorm (proj J w ω) ≤ 22 * sqNorm w} ≤ (1 / 256) * 2^{-128}`. -/
theorem bin1_256_integer_lower_tail_22 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {J : Ω → Matrix (Fin 256) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | sqNorm (proj J w ω) ≤ (22 : ℝ) * sqNorm w} ≤
      (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  set lam : ℝ := 23 / 10
  let g : ℤ → ℝ := fun z => Real.exp (-lam * ((z : ℝ) / l2Norm w) ^ 2)
  let Z : Fin 256 → Ω → ℝ := fun i ω => g (projCoord J w i ω)
  have hZ_ind : iIndepFun Z μ :=
    (hJ.iIndepFun_projCoord w).comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hZ_ae : ∀ i, AEMeasurable (Z i) μ := fun i =>
    (Measurable.of_discrete (f := g)).comp_aemeasurable (aemeasurable_projCoord hJ w i)
  have hZ_le1 : ∀ i ω, Z i ω ≤ 1 := fun i ω =>
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((projCoord J w i ω : ℝ) / l2Norm w)])
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => (Real.exp_pos _).le
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    exact Finset.prod_le_one (fun i _ => hZ_nn i ω) (fun i _ => hZ_le1 i ω)
  have hprod_eq : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ = ∏ i : Fin 256, ∫ ω, Z i ω ∂μ :=
    hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)
  have hrow_le : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5553 / 10000 := by
    intro i
    have heq : Z i = fun ω => Real.exp (-lam * (∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j) ^ 2) := by
      funext ω
      simp only [Z, g, projCoord, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
        Finset.sum_div, u]
      congr 3; refine Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    exact chi_row_laplace_le_5553 hJ u hu i
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5553 / 10000 : ℝ) ^ 256 := by
    rw [hprod_eq]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5553 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_le i)
      _ = (5553 / 10000 : ℝ) ^ 256 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | sqNorm (proj J w ω) ≤ (22 : ℝ) * sqNorm w} ⊆
      {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hprod_exp : ∏ i : Fin 256, Z i ω = Real.exp (-lam * (sqNorm (proj J w ω) / sqNorm w)) := by
      simp only [Z, g, ← Real.exp_sum, sqNorm, div_pow, l2Norm_sq, ← Finset.sum_div,
        ← Finset.mul_sum, projCoord]
    rw [hprod_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : sqNorm (proj J w ω) / sqNorm w ≤ 22 := (div_le_iff₀ hsq_pos).mpr hω
    dsimp only [lam]; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int (Real.exp (-lam * (22 : ℝ)))
  have hprob : μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} ≤
      Real.exp (lam * (22 : ℝ)) * (5553 / 10000 : ℝ) ^ 256 := by
    have hmul1 : Real.exp (-lam * (22 : ℝ)) * Real.exp (lam * (22 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiv : μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} ≤
        (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * (22 : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * (22 : ℝ))).le
      have h2 : Real.exp (-lam * (22 : ℝ)) *
          μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} *
          Real.exp (lam * (22 : ℝ)) =
          μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by
        calc _ = (Real.exp (-lam * (22 : ℝ)) * Real.exp (lam * (22 : ℝ))) *
              μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω} := by ring
          _ = _ := by rw [hmul1, one_mul]
      linarith
    calc μ.real {ω | Real.exp (-lam * (22 : ℝ)) ≤ ∏ i : Fin 256, Z i ω}
        ≤ (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * (22 : ℝ)) := hdiv
      _ ≤ (5553 / 10000 : ℝ) ^ 256 * Real.exp (lam * (22 : ℝ)) :=
          mul_le_mul_of_nonneg_right hE_le (Real.exp_pos _).le
      _ = Real.exp (lam * (22 : ℝ)) * (5553 / 10000 : ℝ) ^ 256 := mul_comm _ _
  exact (measureReal_mono hsub).trans (hprob.trans chernoff_256_const_22_le)

/-- **Single-trial Modular Soundness at `t = 22` (`≤ (1/128) * 2^{-128}`):**
provides exact 7-bit headroom for the 128-nonce rejection-sampling union bound (`BIN1_MAX_NONCE = 127`). -/
theorem bin1_256_modq_soundness_22_128th {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q)
    {J : Ω → Matrix (Fin 256) (Fin m) ℤ} (hJ : IsChiMatrix J μ)
    {w : Fin m → ℤ} {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 1024)
    (hw_bal : ∀ j : Fin m, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2))
    (hwθ : θ ≤ l2Norm w) :
    μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (22 : ℝ) * θ} ≤
      (1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw_ne : w ≠ 0 := by
    intro h0; have : l2Norm w = 0 := by rw [h0, l2Norm, sqNorm]; simp
    linarith
  let c : ℝ := (105 / 100 : ℝ) * θ
  have hc_pos : 0 < c := by positivity
  have hlift : (∀ i : Fin 256, μ.real {ω | |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c} ≤ 1 / 2) →
      μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (22 : ℝ) * θ} ≤
        (1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro hrow
    have hsub : {ω | projModL2Norm J w q ω ≤ Real.sqrt (22 : ℝ) * θ} ⊆
        {ω | (232 : ℝ) ≤ ∑ i : Fin 256,
          if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, projModL2Norm] at hω ⊢
      have hsq : ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 ≤ (22 : ℝ) * θ ^ 2 := by
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hω 2
        rw [l2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num)] at h2
        simpa [sqNorm, projCoord] using h2
      by_contra hlt
      push Not at hlt
      have hgt24 : (24 : ℝ) < ∑ i : Fin 256,
          if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1 := by
        have htot : (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
            (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 256 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin 256,
              (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
              (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 1 := fun i => by
            split_ifs <;> norm_num
          simp [h1]
        linarith
      let bad : Finset (Fin 256) := Finset.univ.filter fun i => ¬(|(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c)
      have hbad_eq : (∑ i : Fin 256, if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) =
          (bad.card : ℝ) := by
        have : ∀ i : Fin 256, (if |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c then (0 : ℝ) else (1 : ℝ)) =
            if ¬(|(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c) then (1 : ℝ) else 0 := fun i => by
          split_ifs <;> rfl
        simp [this, bad]
      rw [hbad_eq] at hgt24
      have hbad_nat : 25 ≤ bad.card := by
        have : (24 : ℕ) < bad.card := by exact_mod_cast hgt24
        omega
      have hlow : (25 : ℝ) * c ^ 2 ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 := by
        calc (25 : ℝ) * c ^ 2 ≤ (bad.card : ℝ) * c ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_nat) (sq_nonneg _)
          _ = ∑ _i ∈ bad, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ bad, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hci : c < |(centeredMod q (projCoord J w i ω) : ℝ)| := not_le.mp (Finset.mem_filter.mp hi).2
              rw [← sq_abs (centeredMod q (projCoord J w i ω) : ℝ)]
              exact pow_le_pow_left₀ hc_pos.le hci.le 2
          _ ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J w i ω) : ℝ)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hc2 : (25 : ℝ) * c ^ 2 = (275625 / 10000 : ℝ) * θ ^ 2 := by dsimp only [c]; ring
      nlinarith [sq_pos_of_pos hθ]
    have hbin := binom_256_half_ge_232_le_256th (hJ.iIndepFun_projCoord w) (aemeasurable_projCoord hJ w)
      (fun z => |(centeredMod q z : ℝ)| ≤ c) hrow
    exact (measureReal_mono hsub).trans (hbin.trans (by
      have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by positivity
      linarith))
  by_cases hR1 : ∃ j : Fin m, 2 * c < |(w j : ℝ)|
  · obtain ⟨j0, hj0⟩ := hR1
    refine hlift fun i => ?_
    have hw_j0 : |(w j0 : ℝ)| ≤ (q : ℝ) / 2 := abs_le.mpr ⟨by linarith [(hw_bal j0).1], (hw_bal j0).2⟩
    exact chi_peaked_perRow_le_half hq hJ w i j0 hw_j0 hj0
  · push Not at hR1
    by_cases hR2 : (q : ℝ) / 64 < l2Norm w
    · refine hlift fun i => ?_
      have hinf : ∀ j : Fin m, Real.pi * (128 : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
        intro j
        have h1 : |(w j : ℝ)| ≤ 2 * c := hR1 j
        have h2 : (128 : ℝ) * (2 * c) ≤ (q : ℝ) / 2 := by dsimp only [c]; linarith
        have h3 : Real.pi * (128 : ℝ) * |(w j : ℝ)| ≤ Real.pi * ((q : ℝ) / 2) := by
          nlinarith [Real.pi_pos]
        rw [div_le_iff₀ hqpos]; linarith
      have hsmall : Real.pi * (128 : ℝ) * c / (q : ℝ) < Real.pi / 2 := by
        have h2 : (128 : ℝ) * c < (q : ℝ) / 4 := by dsimp only [c]; linarith
        rw [div_lt_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hfejer := chi_row_fejer_bound_sharp (L := 128) (by norm_num) hq J hJ w i hc_pos.le hinf hsmall
      have harg_le : Real.pi * (128 : ℝ) * c / (q : ℝ) ≤ 42 / 100 := by
        have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have hc_le : 128 * c ≤ (13125 / 100000 : ℝ) * (q : ℝ) := by dsimp only [c]; linarith
        rw [div_le_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have harg_nn : 0 ≤ Real.pi * (128 : ℝ) * c / (q : ℝ) := by positivity
      have hcos_ge : (9 / 10 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (128 : ℝ) * c / (q : ℝ))
        have hsq : (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ harg_nn harg_le 2
        linarith
      have hcos2_ge : (81 / 100 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hcos_ge 2
        linarith
      set a : ℝ := Real.pi ^ 2 * sqNorm w / (q : ℝ) ^ 2
      have ha_gt : Real.pi ^ 2 / 4096 < a := by
        have hsq_gt : ((q : ℝ) / 64) ^ 2 < sqNorm w := by
          rw [← l2Norm_sq]; exact pow_lt_pow_left₀ hR2 (by positivity) (by norm_num)
        dsimp only [a]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        nlinarith [show ((q : ℝ) / 64) ^ 2 = (q : ℝ) ^ 2 / 4096 by ring]
      have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
      have hsum_le := fejer_gaussian_sum_le ha_pos 128
      have hsum_eq : (∑ u ∈ Finset.Ico (1 : ℕ) 128,
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) =
          ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun u _ => by congr 1; dsimp only [a]; ring
      rw [hsum_eq] at hfejer
      have hsqrt_le : Real.sqrt (Real.pi / a) ≤ 37 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        have h1 : Real.pi / a ≤ 4096 / Real.pi := by
          rw [div_le_div_iff₀ ha_pos Real.pi_pos]
          have := mul_lt_mul_of_pos_right ha_gt (by norm_num : (0 : ℝ) < 4096)
          have h4096 : Real.pi ^ 2 / 4096 * 4096 = Real.pi ^ 2 := by ring
          linarith
        have h2 : 4096 / Real.pi ≤ 37 ^ 2 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        linarith
      have hnum_le : 1 + 2 * ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2)) ≤ 38 := by
        linarith [hsum_le, hsqrt_le]
      have hden_ge : (128 : ℝ) * (81 / 100) ≤ (128 : ℝ) * Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_left hcos2_ge (by norm_num)
      have hfrac_le : (1 + 2 * ∑ u ∈ Finset.Ico (1 : ℕ) 128, Real.exp (-(a * (u : ℝ) ^ 2))) /
          ((128 : ℝ) * Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by linarith)]
        linarith
      exact hfejer.trans hfrac_le
    · push Not at hR2
      have hwrap_row : ∀ i : Fin 256,
          μ.real {ω | (q : ℝ) / 2 < |(rowInner J w i ω)|} ≤ 2 * Real.exp (-512) := by
        intro i
        have hsg := n0_rowSubgaussian μ J hJ w i
        have hpos_v : (0 : ℝ) < sqNorm w := sqNorm_pos hw_ne
        have htail_pos := hsg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
        have htail_neg := hsg.neg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
        have hsub_abs : {ω | (q : ℝ) / 2 < |rowInner J w i ω|} ⊆
            {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} ∪ {ω | (q : ℝ) / 2 ≤ (-rowInner J w i) ω} := by
          intro ω hω; simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
          rcases lt_abs.mp hω with h | h
          · exact Or.inl h.le
          · exact Or.inr h.le
        have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * (((sqNorm w).toNNReal : ℝ≥0) : ℝ))) ≤ Real.exp (-512) := by
          have hcast : (((sqNorm w).toNNReal : ℝ≥0) : ℝ) = sqNorm w :=
            Real.coe_toNNReal _ (sqNorm_nonneg w)
          rw [hcast]
          have hsq_le : sqNorm w ≤ ((q : ℝ) / 64) ^ 2 := by
            rw [← l2Norm_sq]; exact pow_le_pow_left₀ (l2Norm_nonneg _) hR2 2
          apply Real.exp_le_exp.mpr
          have h1 : (512 : ℝ) * (2 * sqNorm w) ≤ ((q : ℝ) / 2) ^ 2 := by nlinarith
          have h2 : (512 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) :=
            (le_div_iff₀ (by positivity)).mpr h1
          have hneg : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by ring
          linarith
        have h1 : μ.real {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} ≤ Real.exp (-512) :=
          htail_pos.trans hexp_le
        have h2 : μ.real {ω | (q : ℝ) / 2 ≤ (-rowInner J w i) ω} ≤ Real.exp (-512) :=
          htail_neg.trans hexp_le
        exact (measureReal_mono hsub_abs).trans ((measureReal_union_le _ _).trans (by linarith))
      let W : Set Ω := ⋃ i : Fin 256, {ω | (q : ℝ) / 2 < |rowInner J w i ω|}
      have hsub_tot : {ω | projModL2Norm J w q ω ≤ Real.sqrt (22 : ℝ) * θ} ⊆
          {ω | sqNorm (proj J w ω) ≤ (22 : ℝ) * sqNorm w} ∪ W := by
        intro ω hω
        by_cases hW : ω ∈ W
        · exact Or.inr hW
        · left
          simp only [Set.mem_setOf_eq, projModL2Norm] at hω ⊢
          have hnowrap : ∀ i : Fin 256, |(centeredMod q (proj J w ω i) : ℝ)| = |((proj J w ω i : ℤ) : ℝ)| := by
            intro i
            have hi : ¬((q : ℝ) / 2 < |rowInner J w i ω|) := fun hc =>
              hW (Set.mem_iUnion.mpr ⟨i, hc⟩)
            exact abs_centeredMod_eq_of_abs_le_half_q hq (le_of_not_gt hi)
          have hnorm_eq : l2Norm (fun i => centeredMod q (proj J w ω i)) = l2Norm (proj J w ω) := by
            simp only [l2Norm, sqNorm]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_
            rw [← sq_abs, hnowrap i, sq_abs]
          rw [hnorm_eq] at hω
          have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hω 2
          rw [l2Norm_sq, mul_pow, Real.sq_sqrt (by norm_num)] at h2
          have hθ2 : θ ^ 2 ≤ sqNorm w := by
            rw [← l2Norm_sq]; exact pow_le_pow_left₀ hθ.le hwθ 2
          nlinarith
      have hW_le : μ.real W ≤ 512 * Real.exp (-512) := by
        calc μ.real W ≤ ∑ i : Fin 256, μ.real {ω | (q : ℝ) / 2 < |rowInner J w i ω|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _i : Fin 256, (2 * Real.exp (-512)) := Finset.sum_le_sum fun i _ => hwrap_row i
          _ = 512 * Real.exp (-512) := by simp; ring
      have h512_tiny : 512 * Real.exp (-512) ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
        have he4 : Real.exp (-4) ≤ 1 / 50 := by
          have ht := exp_neg_le_inv_taylor (x := (4 : ℝ)) (by norm_num) (by norm_num : 0 < 10)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at ht
          norm_num at ht; linarith
        have he512 : Real.exp (-512) ≤ (1 / 50 : ℝ) ^ 128 := by
          rw [show (-512 : ℝ) = ((128 : ℕ) : ℝ) * (-4 : ℝ) by norm_num, Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le he4 128
        have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = (1 / 2 : ℝ) ^ 128 := by
          rw [show (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ by norm_num, ← inv_pow, ← one_div]
        rw [hinv]
        have h50 : (512 : ℝ) * (1 / 50 : ℝ) ^ 128 ≤ (1 / 256 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
          have h25 : (512 : ℝ) ≤ (1 / 256 : ℝ) * (25 : ℝ) ^ 128 := by
            have h1 : (25 : ℝ) ^ 5 ≤ (25 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
            linarith [show (512 : ℝ) ≤ (1 / 256 : ℝ) * (25 : ℝ) ^ 5 by norm_num]
          have hmul := mul_le_mul_of_nonneg_right h25 (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ 128)
          have hsimp : (1 / 256 : ℝ) * (25 : ℝ) ^ 128 * (1 / 50 : ℝ) ^ 128 = (1 / 256 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
            rw [mul_assoc, ← mul_pow]; norm_num
          linarith
        linarith [mul_le_mul_of_nonneg_left he512 (by norm_num : (0 : ℝ) ≤ 512)]
      have hint_low := bin1_256_integer_lower_tail_22 hJ hw_ne
      calc μ.real {ω | projModL2Norm J w q ω ≤ Real.sqrt (22 : ℝ) * θ}
          ≤ μ.real ({ω | sqNorm (proj J w ω) ≤ (22 : ℝ) * sqNorm w} ∪ W) := measureReal_mono hsub_tot
        _ ≤ μ.real {ω | sqNorm (proj J w ω) ≤ (22 : ℝ) * sqNorm w} + μ.real W :=
            measureReal_union_le _ _
        _ ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) + (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) :=
            add_le_add hint_low (hW_le.trans h512_tiny)
        _ = (1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by ring

/-- **128-Nonce Rejection-Sampling Union-Bound Soundness (`BIN1_MAX_NONCE = 127`):**
For ANY family of 128 projection matrices `(J^{(k)})_{k ∈ Fin 128}` whose marginals are `Bin₁^{256 × m}`
(no cross-nonce independence required), the probability that ANY nonce `k ∈ {0, ..., 127}` compresses
a balanced vector `w` with `‖w‖₂ ≥ θ` below `√22 · θ` modulo `q` is at most `2^{-128}`. -/
theorem bin1_256_modq_soundness_128nonce {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q)
    {J : Fin 128 → Ω → Matrix (Fin 256) (Fin m) ℤ}
    (hJ : ∀ k : Fin 128, IsChiMatrix (J k) μ)
    {w : Fin m → ℤ} {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 1024)
    (hw_bal : ∀ j : Fin m, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2))
    (hwθ : θ ≤ l2Norm w) :
    μ.real (⋃ k : Fin 128, {ω | projModL2Norm (J k) w q ω ≤ Real.sqrt (22 : ℝ) * θ}) ≤
      (2 : ℝ) ^ (-(128 : ℤ)) := by
  calc μ.real (⋃ k : Fin 128, {ω | projModL2Norm (J k) w q ω ≤ Real.sqrt (22 : ℝ) * θ})
      ≤ ∑ k : Fin 128, μ.real {ω | projModL2Norm (J k) w q ω ≤ Real.sqrt (22 : ℝ) * θ} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin 128, ((1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ))) :=
        Finset.sum_le_sum fun k _ => bin1_256_modq_soundness_22_128th hq (hJ k) hθ hθq hw_bal hwθ
    _ = (2 : ℝ) ^ (-(128 : ℤ)) := by simp

/-- **128-Nonce Extraction Slack Arithmetic (`BIN1_EXTRACTION_FACTOR = 2.50`):**
With `BIN1_MAX_NONCE = 127` (`t = 22`), verifier check `‖J w‖₂² ≤ 136 β²` implies
`‖w‖₂ ≤ √(136 / 22) β ≈ 2.486 β < 2.50 β`. -/
theorem bin1_extraction_factor_lt_250 :
    Real.sqrt (136 / (22 : ℝ)) < 25 / 10 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Talon.Bin1CramerChernoff
