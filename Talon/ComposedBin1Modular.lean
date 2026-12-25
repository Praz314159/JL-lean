/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss and Module-SIS core.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Talon.Defs
import Talon.Analytic.BlockIndep
import Talon.AsymptoticJL
import Talon.ComposedKNModular
import Talon.Bin1CramerChernoff

/-!
# Exact CLT-Free 2-Level Composed `Bin₁⁽²⁾` Modular Soundness (`S_proj = 6×`, 0 axioms)

Machine-checked proof of unconditional 128-bit CLT-free modular soundness for the 2-level composed
dense `Bin₁` Kronecker projection `Π⁽²⁾ = J₂ · (I_M ⊗ J₁)` used in Talon (`Bin1Proj2Level`,
`crates/talon-math/src/kn/bin1.rs`), where `J₁ ← Bin₁^{256 × n}` and `J₂ ← Bin₁^{256 × (M · 256)}`
are independent:

1. **`bin1Stage_integer_lower_tail_25`**: Stage-1 Kronecker integer lower tail via Jensen
   convexity (`t ↦ exp(-(23/10) t)`) with **zero union bound over `M`**:
   for EVERY `M ≥ 1`, `n ≥ 1`, `J₁ ← Bin₁^{256 × n}`, and `X : Fin M → Fin n → ℤ` with `‖X‖_F > 0`:
   `Pr[∑_k ‖J₁ X_k‖₂² ≤ 25 · ‖X‖_F²] ≤ (1/4) · 2^{-128}`.
2. **`bin1Stage_modq_soundness_25`**: Stage-1 Kronecker modular soundness with **zero `√M` loss**
   in either threshold or modulus headroom:
   for EVERY `1 ≤ M ≤ 2¹⁶`, EVERY modulus `q > 0` (odd or even!), EVERY `0 < θ ≤ q / 1024`,
   and EVERY balanced `X ∈ [-q/2, q/2]^{M × n}` with `θ² ≤ ‖X‖_F²`:
   `Pr[∑_k ‖J₁ X_k mod q‖₂² ≤ 25 · θ²] ≤ (1/2) · 2^{-128}`.
3. **`bin1_2level_modq_soundness`**: Full 2-level composed `Bin₁⁽²⁾` modular soundness:
   for EVERY `1 ≤ M ≤ 2¹⁶`, EVERY modulus `q > 0` (odd or even!), independent `J₁ ← Bin₁^{256 × n}`
   and `J₂ ← Bin₁^{256 × (M · 256)}`, EVERY `0 < θ ≤ q / 5120`, and EVERY balanced
   `w ∈ [-q/2, q/2]^{M · n}` with `θ ≤ ‖w‖₂`:
   `Pr[‖J₂ (I_M ⊗ J₁) w mod q‖₂ ≤ 25 · θ] ≤ 2^{-128}`.
4. **`bin1_2level_extraction_factor_lt_6`**:
   With verifier check `‖Π⁽²⁾ w‖₂² ≤ 136² β²`, the extracted witness satisfies
   `‖w‖₂ ≤ (136 / 25) β = 5.44 β < 6 β`, directly justifying `BIN1_2L_EXTRACTION_FACTOR = 6`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Talon.ComposedBin1Modular

open Talon.KaneNelson Talon.Asymptotic Talon.StructuredKaneNelson Talon.ComposedKNModular Talon.Bin1CramerChernoff

/-! ### 1. Numerical Constants & Stage-1 Jensen Integer Lower Tail (`t = 25`) -/

/-- Exact Chernoff constant at `t = 25`:
`exp((23/10) * 25) * (5553/10000)^256 ≤ (1/4) * 2^{-128}` (exact LHS ≈ `0.0127 * 2^{-128}`). -/
theorem bin1_256_chernoff_25_le :
    Real.exp ((23 / 10 : ℝ) * 25) * (5553 / 10000 : ℝ) ^ 256 ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  -- 256-th root reduction: `exp(575 / 2560) * (5553/10000) * √2 ≤ 99/100`, and `(99/100)^256 ≤ 1/4`!
  have heb := Real.exp_bound (x := (575 / 2560 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hexp_q : Real.exp (575 / 2560 : ℝ) ≤ 1252 / 1000 := by
    have hle := (abs_sub_le_iff.mp heb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
    norm_num at hle
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbase : Real.exp (575 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤ 99 / 100 := by
    have h1 : Real.exp (575 / 2560 : ℝ) * (5553 / 10000 : ℝ) ≤ (1252 / 1000) * (5553 / 10000) :=
      mul_le_mul_of_nonneg_right hexp_q (by norm_num)
    have h2 : Real.exp (575 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤
        (1252 / 1000) * (5553 / 10000) * (14143 / 10000) :=
      mul_le_mul h1 hsqrt2 (Real.sqrt_nonneg _) (by norm_num)
    linarith [show (1252 / 1000 : ℝ) * (5553 / 10000) * (14143 / 10000) ≤ 99 / 100 by norm_num]
  have hpow256 : (Real.exp (575 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 ≤
      (99 / 100 : ℝ) ^ 256 :=
    pow_le_pow_left₀ (by positivity) hbase 256
  have hlhs_eq : (Real.exp (575 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 =
      Real.exp ((23 / 10 : ℝ) * 25) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : ((256 : ℕ) : ℝ) * (575 / 2560 : ℝ) = (23 / 10 : ℝ) * 25 := by norm_num
    have h2 : Real.sqrt 2 ^ 256 = (2 : ℝ) ^ 128 := by
      rw [show (256 : ℕ) = 2 * 128 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
  have hrhs_num : (99 / 100 : ℝ) ^ 256 ≤ 1 / 4 := by
    have h16 : (99 / 100 : ℝ) ^ 16 ≤ 86 / 100 := by norm_num
    have h256 : ((99 / 100 : ℝ) ^ 16) ^ 16 ≤ (86 / 100 : ℝ) ^ 16 :=
      pow_le_pow_left₀ (by positivity) h16 16
    have h16b : (86 / 100 : ℝ) ^ 16 ≤ 1 / 4 := by norm_num
    rw [show (256 : ℕ) = 16 * 16 by rfl, pow_mul]
    linarith
  rw [hlhs_eq] at hpow256
  have hmul := hpow256.trans hrhs_num
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ := by norm_num
  rw [hinv]
  calc Real.exp ((23 / 10 : ℝ) * 25) * (5553 / 10000 : ℝ) ^ 256
      = (Real.exp ((23 / 10 : ℝ) * 25) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128) *
          ((2 : ℝ) ^ 128)⁻¹ := by field_simp [hpos2.ne']
    _ ≤ (1 / 4 : ℝ) * ((2 : ℝ) ^ 128)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)

/-- **Stage-1 Kronecker Integer Lower Tail (`t = 25`, zero union bound over `M` via Jensen):**
For EVERY `M ≥ 1`, `n ≥ 1`, `J₁ ← Bin₁^{256 × n}`, and every `X : Fin M → Fin n → ℤ` with
`‖X‖_F² = ∑_k ‖X_k‖₂² > 0`:
`μ.real {ω | ∑ k : Fin M, sqNorm (proj J₁ (X k) ω) ≤ 25 * matSqNorm (fun k j => (X k j : ℝ))}
  ≤ (1 / 4) * 2^{-128}`. -/
theorem bin1Stage_integer_lower_tail_25 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n : ℕ} {J : Ω → Matrix (Fin 256) (Fin n) ℤ}
    (hJ : IsChiMatrix J μ) (X : Fin M → Fin n → ℤ)
    (hX : 0 < matSqNorm (fun k j => (X k j : ℝ))) :
    μ.real {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
        25 * matSqNorm (fun k j => (X k j : ℝ))} ≤
      (1 / 4 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  classical
  set lam : ℝ := 23 / 10
  set tot : ℝ := matSqNorm (fun k j => (X k j : ℝ))
  let s_k : Fin M → ℝ := fun k => sqNorm (X k)
  let p_k : Fin M → ℝ := fun k => s_k k / tot
  have htot_eq : ∑ k : Fin M, s_k k = tot := rfl
  have hp_nn : ∀ k, 0 ≤ p_k k := fun k => div_nonneg (sqNorm_nonneg (X k)) hX.le
  have hp_sum : ∑ k : Fin M, p_k k = 1 := by
    simp only [p_k, ← Finset.sum_div, htot_eq]
    exact div_self hX.ne'
  let S : Finset (Fin M) := Finset.univ.filter fun k => 0 < s_k k
  have hp_sumS : ∑ k ∈ S, p_k k = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have h0 : s_k k = 0 := le_antisymm hk (sqNorm_nonneg (X k))
    simp [p_k, h0]
  let u_k : Fin M → Fin n → ℝ := fun k j => (X k j : ℝ) / Real.sqrt (s_k k)
  have hu_unit : ∀ k ∈ S, ∑ j : Fin n, (u_k k j) ^ 2 = 1 := by
    intro k hk
    have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
    simp only [u_k, div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  -- Row-level energy `E i ω = (∑ k, (rowInner J (X k) i ω)²) / tot` and `Z i ω = exp(-lam * E i ω)`.
  let rowFn : (Fin n → ℝ) → ℝ := fun r =>
    Real.exp (-lam * ((∑ k : Fin M, (∑ j : Fin n, r j * (X k j : ℝ)) ^ 2) / tot))
  have hrowFn_meas : Measurable rowFn := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine (Finset.measurable_sum Finset.univ fun k _ => ?_).div_const tot
    exact (Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_pi_apply j).mul measurable_const).pow_const 2
  have hRowReal : iIndepFun (fun i : Fin 256 => fun ω (j : Fin n) => ((J ω i j : ℤ) : ℝ)) μ :=
    Analytic.iIndepFun_blocks hJ.indep (fun p => (hJ.entry p).aemeasurable)
  let Z : Fin 256 → Ω → ℝ := fun i ω => rowFn (fun j => ((J ω i j : ℤ) : ℝ))
  have hZ_ind : iIndepFun Z μ := hRowReal.comp (fun _ => rowFn) (fun _ => hrowFn_meas)
  have hZ_ae : ∀ i : Fin 256, AEMeasurable (Z i) μ := fun i =>
    hrowFn_meas.comp_aemeasurable
      (aemeasurable_pi_lambda _ fun j => (hJ.entry (i, j)).aemeasurable)
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => (Real.exp_pos _).le
  have hZ_le1 : ∀ i ω, Z i ω ≤ 1 := fun i ω => by
    apply Real.exp_le_one_iff.mpr
    have hnum : 0 ≤ (∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX.le
    dsimp only [lam]; nlinarith
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    exact Finset.prod_le_one (fun i _ => hZ_nn i ω) (fun i _ => hZ_le1 i ω)
  -- Per-row Jensen bound: `∫ Z i ∂μ ≤ 5553 / 10000`!
  have hrow_le : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5553 / 10000 := by
    intro i
    have hjensen : ∀ ω, Z i ω ≤
        ∑ k ∈ S, p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) := by
      intro ω
      have harg : -lam * ((∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot) =
          ∑ k ∈ S, p_k k • (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
        have hzero : ∀ k : Fin M, k ∉ S →
            -lam * ((∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2 / tot) = 0 := by
          intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
          have hXk0 : ∀ j : Fin n, (X k j : ℝ) = 0 := fun j => by
            have hle : ((X k j : ℝ)) ^ 2 ≤ s_k k :=
              Finset.single_le_sum (f := fun j => ((X k j : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            have : ((X k j : ℝ)) ^ 2 = 0 := le_antisymm (hle.trans hk) (sq_nonneg _)
            exact sq_eq_zero_iff.mp this
          simp [hXk0]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hzero k hk)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
        have hsq : 0 < Real.sqrt (s_k k) := Real.sqrt_pos.mpr hpos
        have hsum_eq : (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) =
            Real.sqrt (s_k k) * ∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [u_k]; field_simp [hsq.ne']
        rw [hsum_eq, mul_pow, Real.sq_sqrt hpos.le, smul_eq_mul]
        dsimp only [p_k]; ring
      change Real.exp (-lam * ((∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot)) ≤ _
      rw [harg]
      have hc := convexOn_exp.map_sum_le (fun k _ => hp_nn k) hp_sumS
        (fun k _ => Set.mem_univ (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2))
      simpa only [smul_eq_mul] using hc
    have hint_k : ∀ k ∈ S,
        Integrable (fun ω => p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2)) μ := by
      intro k _
      refine (Integrable.mono' (integrable_const (1 : ℝ)) ?_
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by dsimp only [lam]; nlinarith [sq_nonneg (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j)]))).const_mul (p_k k)
      have hdot : AEMeasurable (fun ω => ∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hJ.entry (i, j)).aemeasurable.mul_const _
      exact (Real.continuous_exp.measurable.comp_aemeasurable
        ((hdot.pow_const 2).const_mul (-lam))).aestronglyMeasurable
    have hint_Zi : Integrable (Z i) μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hZ_ae i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hZ_nn i ω)]; exact hZ_le1 i ω)
    calc ∫ ω, Z i ω ∂μ
        ≤ ∫ ω, (∑ k ∈ S, p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2)) ∂μ :=
          integral_mono hint_Zi (integrable_finsetSum S hint_k) hjensen
      _ = ∑ k ∈ S, p_k k * ∫ ω, Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) ∂μ := by
          rw [integral_finsetSum S hint_k]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ ≤ ∑ k ∈ S, p_k k * (5553 / 10000 : ℝ) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (chi_row_laplace_le_5553 hJ (u_k k) (hu_unit k hk) i) (hp_nn k)
      _ = (∑ k ∈ S, p_k k) * (5553 / 10000 : ℝ) := (Finset.sum_mul S p_k _).symm
      _ = 5553 / 10000 := by rw [hp_sumS, one_mul]
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5553 / 10000 : ℝ) ^ 256 := by
    rw [hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5553 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_le i)
      _ = (5553 / 10000 : ℝ) ^ 256 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤ 25 * tot} ⊆
      {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hprod_exp : ∏ i : Fin 256, Z i ω =
        Real.exp (-lam * ((∑ k : Fin M, sqNorm (proj J (X k) ω)) / tot)) := by
      simp only [Z, rowFn, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
      congr 3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sqNorm, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [hprod_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : (∑ k : Fin M, sqNorm (proj J (X k) ω)) / tot ≤ 25 := (div_le_iff₀ hX).mpr hω
    dsimp only [lam]; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int (Real.exp (-lam * 25))
  have hprob : μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} ≤
      Real.exp (lam * 25) * (5553 / 10000 : ℝ) ^ 256 := by
    have hmul1 : Real.exp (-lam * 25) * Real.exp (lam * 25) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiv : μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} ≤
        (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * 25) := by
      have h1 := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * 25)).le
      have h2 : Real.exp (-lam * 25) *
          μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} *
          Real.exp (lam * 25) =
          μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} := by
        calc _ = (Real.exp (-lam * 25) * Real.exp (lam * 25)) *
              μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω} := by ring
          _ = _ := by rw [hmul1, one_mul]
      linarith
    calc μ.real {ω | Real.exp (-lam * 25) ≤ ∏ i : Fin 256, Z i ω}
        ≤ (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * 25) := hdiv
      _ ≤ (5553 / 10000 : ℝ) ^ 256 * Real.exp (lam * 25) :=
          mul_le_mul_of_nonneg_right hE_le (Real.exp_pos _).le
      _ = Real.exp (lam * 25) * (5553 / 10000 : ℝ) ^ 256 := mul_comm _ _
  exact (measureReal_mono hsub).trans (hprob.trans bin1_256_chernoff_25_le)

/-! ### 2. Stage-1 Kronecker Modular Soundness (`≤ (1/2) * 2^{-128}`, zero `√M` loss) -/

/-- **Stage-1 Kronecker Modular Soundness (`≤ (1/2) * 2^{-128}`, zero `√M` headroom loss):**
For EVERY `M ≤ 2¹⁶`, EVERY modulus `q > 0` (odd or even!), EVERY `J ← Bin₁^{256 × n}`,
EVERY `0 < θ ≤ q / 1024`, and EVERY balanced `X : Fin M → Fin n → ℤ` with `θ² ≤ ‖X‖_F²`:
`μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ²}
  ≤ (1 / 2) * 2^{-128}`. -/
theorem bin1Stage_modq_soundness_25 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n q : ℕ} (hM : M ≤ 2 ^ 16) (hq : 0 < q)
    {J : Ω → Matrix (Fin 256) (Fin n) ℤ} (hJ : IsChiMatrix J μ)
    (X : Fin M → Fin n → ℤ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 1024)
    (hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2)
    (hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ))) :
    μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ ^ 2} ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let c : ℝ := (105 / 100 : ℝ) * θ
  have hc_pos : 0 < c := by positivity
  -- Helper: any single slice `k0` with per-row `≤ 1/2` at threshold `c = 1.05 θ` lifts to `≤ (1/2) * 2^{-128}`!
  have hlift : ∀ k0 : Fin M,
      (∀ i : Fin 256, μ.real {ω | |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c} ≤ 1 / 2) →
      μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ ^ 2} ≤
        (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro k0 hrow
    have hsub : {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ ^ 2} ⊆
        {ω | (232 : ℝ) ≤ ∑ i : Fin 256,
          if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have hsq : ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 ≤ 25 * θ ^ 2 := by
        have hk : sqNorm (fun i => centeredMod q (projCoord J (X k0) i ω)) ≤
            ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) :=
          Finset.single_le_sum (f := fun k => sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)))
            (fun k _ => sqNorm_nonneg _) (Finset.mem_univ k0)
        exact hk.trans hω
      by_contra hlt
      push Not at hlt
      have hgt24 : (24 : ℝ) < ∑ i : Fin 256,
          if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1 := by
        have htot : (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
            (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 256 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin 256,
              (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
              (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 1 := fun i => by
            split_ifs <;> norm_num
          simp [h1]
        linarith
      let bad : Finset (Fin 256) := Finset.univ.filter fun i => ¬(|(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c)
      have hbad_eq : (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) =
          (bad.card : ℝ) := by
        have : ∀ i : Fin 256, (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else (1 : ℝ)) =
            if ¬(|(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c) then (1 : ℝ) else 0 := fun i => by
          split_ifs <;> rfl
        simp [this, bad]
      rw [hbad_eq] at hgt24
      have hbad_nat : 25 ≤ bad.card := by
        have : (24 : ℕ) < bad.card := by exact_mod_cast hgt24
        omega
      have hlow : (25 : ℝ) * c ^ 2 ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 := by
        calc (25 : ℝ) * c ^ 2 ≤ (bad.card : ℝ) * c ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_nat) (sq_nonneg _)
          _ = ∑ _i ∈ bad, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ bad, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hci : c < |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| := not_le.mp (Finset.mem_filter.mp hi).2
              rw [← sq_abs (centeredMod q (projCoord J (X k0) i ω) : ℝ)]
              exact pow_le_pow_left₀ hc_pos.le hci.le 2
          _ ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hc2 : (25 : ℝ) * c ^ 2 = (275625 / 10000 : ℝ) * θ ^ 2 := by dsimp only [c]; ring
      nlinarith [sq_pos_of_pos hθ]
    have hbin := binom_256_half_ge_232_le_half (hJ.iIndepFun_projCoord (X k0))
      (aemeasurable_projCoord hJ (X k0)) (fun z => |(centeredMod q z : ℝ)| ≤ c) hrow
    exact (measureReal_mono hsub).trans hbin
  -- Three regimes across all `M` slices:
  by_cases hR1 : ∃ k0 : Fin M, ∃ j0 : Fin n, 2 * c < |(X k0 j0 : ℝ)|
  · obtain ⟨k0, j0, hj0⟩ := hR1
    refine hlift k0 fun i => chi_peaked_perRow_le_half hq hJ (X k0) i j0 (hX_bal k0 j0) hj0
  · push Not at hR1
    by_cases hR2 : ∃ k0 : Fin M, (q : ℝ) / 64 < l2Norm (X k0)
    · obtain ⟨k0, hk0⟩ := hR2
      refine hlift k0 fun i => ?_
      have hinf : ∀ j : Fin n, Real.pi * (128 : ℝ) * |(X k0 j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
        intro j
        have h1 : |(X k0 j : ℝ)| ≤ 2 * c := hR1 k0 j
        have h2 : (128 : ℝ) * (2 * c) ≤ (q : ℝ) / 2 := by dsimp only [c]; linarith
        have h3 : Real.pi * (128 : ℝ) * |(X k0 j : ℝ)| ≤ Real.pi * ((q : ℝ) / 2) := by
          nlinarith [Real.pi_pos]
        rw [div_le_iff₀ hqpos]; linarith
      have hsmall : Real.pi * (128 : ℝ) * c / (q : ℝ) < Real.pi / 2 := by
        have h2 : (128 : ℝ) * c < (q : ℝ) / 4 := by dsimp only [c]; linarith
        rw [div_lt_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hfejer := chi_row_fejer_bound_sharp (L := 128) (by norm_num) hq J hJ (X k0) i hc_pos.le hinf hsmall
      have harg_le : Real.pi * (128 : ℝ) * c / (q : ℝ) ≤ 42 / 100 := by
        have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have hc_le : 128 * c ≤ (13125 / 100000 : ℝ) * (q : ℝ) := by dsimp only [c]; linarith
        rw [div_le_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hcos_ge : (9 / 10 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (128 : ℝ) * c / (q : ℝ))
        have hsq : (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) harg_le 2
        linarith
      have hcos2_ge : (81 / 100 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hcos_ge 2
        linarith
      set a : ℝ := Real.pi ^ 2 * sqNorm (X k0) / (q : ℝ) ^ 2
      have ha_gt : Real.pi ^ 2 / 4096 < a := by
        have hsq_gt : ((q : ℝ) / 64) ^ 2 < sqNorm (X k0) := by
          rw [← l2Norm_sq]; exact pow_lt_pow_left₀ hk0 (by positivity) (by norm_num)
        dsimp only [a]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        nlinarith [show ((q : ℝ) / 64) ^ 2 = (q : ℝ) ^ 2 / 4096 by ring]
      have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
      have hsum_le := fejer_gaussian_sum_le ha_pos 128
      have hsum_eq : (∑ u ∈ Finset.Ico (1 : ℕ) 128,
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm (X k0) / (q : ℝ) ^ 2))) =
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
    · -- Regime 3: EVERY slice `k` satisfies `l2Norm (X k) ≤ q / 64`!
      push Not at hR2
      have hwrap_row : ∀ (k : Fin M) (i : Fin 256),
          μ.real {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} ≤ 2 * Real.exp (-512) := by
        intro k i
        by_cases hXk0 : sqNorm (X k) = 0
        · have hrow0 : ∀ ω, rowInner J (X k) i ω = 0 := fun ω => by
            unfold rowInner proj Matrix.mulVec dotProduct
            have h0 : ∀ j : Fin n, X k j = 0 := fun j => by
              have hle : ((X k j : ℝ)) ^ 2 ≤ sqNorm (X k) :=
                Finset.single_le_sum (f := fun j => ((X k j : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              have : ((X k j : ℝ)) ^ 2 = 0 := le_antisymm (hle.trans hXk0.le) (sq_nonneg _)
              exact Int.cast_eq_zero.mp (sq_eq_zero_iff.mp this)
            simp [h0]
          have hemp : {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} = ∅ := by
            ext ω; simp [hrow0 ω]; linarith
          rw [hemp, measureReal_empty]; positivity
        · have hpos_v : 0 < sqNorm (X k) := lt_of_le_of_ne (sqNorm_nonneg (X k)) (Ne.symm hXk0)
          have hsg := n0_rowSubgaussian μ J hJ (X k) i
          have htail_pos := hsg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
          have htail_neg := hsg.neg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
          have hsub_abs : {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} ⊆
              {ω | (q : ℝ) / 2 ≤ rowInner J (X k) i ω} ∪ {ω | (q : ℝ) / 2 ≤ (-rowInner J (X k) i) ω} := by
            intro ω hω; simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
            rcases lt_abs.mp hω with h | h
            · exact Or.inl h.le
            · exact Or.inr h.le
          have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * (((sqNorm (X k)).toNNReal : ℝ≥0) : ℝ))) ≤
              Real.exp (-512) := by
            rw [Real.coe_toNNReal _ (sqNorm_nonneg (X k))]
            have hsq_le : sqNorm (X k) ≤ ((q : ℝ) / 64) ^ 2 := by
              rw [← l2Norm_sq]; exact pow_le_pow_left₀ (l2Norm_nonneg _) (hR2 k) 2
            apply Real.exp_le_exp.mpr
            have h1 : (512 : ℝ) * (2 * sqNorm (X k)) ≤ ((q : ℝ) / 2) ^ 2 := by nlinarith
            have h2 : (512 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) :=
              (le_div_iff₀ (by positivity)).mpr h1
            have hneg : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) := by ring
            linarith
          exact (measureReal_mono hsub_abs).trans
            ((measureReal_union_le _ _).trans (by linarith [htail_pos.trans hexp_le, htail_neg.trans hexp_le]))
      let W : Set Ω := ⋃ p : Fin M × Fin 256, {ω | (q : ℝ) / 2 < |rowInner J (X p.1) p.2 ω|}
      have hsub_tot : {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ ^ 2} ⊆
          {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤ 25 * matSqNorm (fun k j => (X k j : ℝ))} ∪ W := by
        intro ω hω
        by_cases hW : ω ∈ W
        · exact Or.inr hW
        · left
          simp only [Set.mem_setOf_eq] at hω ⊢
          have heq_sum : ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) =
              ∑ k : Fin M, sqNorm (proj J (X k) ω) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold sqNorm
            refine Finset.sum_congr rfl fun i _ => ?_
            have hni : ¬((q : ℝ) / 2 < |rowInner J (X k) i ω|) := fun hc =>
              hW (Set.mem_iUnion.mpr ⟨(k, i), hc⟩)
            have habs := abs_centeredMod_eq_of_abs_le_half_q hq (le_of_not_gt hni)
            change ((centeredMod q (proj J (X k) ω i) : ℤ) : ℝ) ^ 2 = ((proj J (X k) ω i : ℤ) : ℝ) ^ 2
            rw [← sq_abs ((centeredMod q (proj J (X k) ω i) : ℤ) : ℝ), habs, sq_abs]
          rw [heq_sum] at hω
          nlinarith
      have hW_le : μ.real W ≤ (2 ^ 16 : ℝ) * 512 * Real.exp (-512) := by
        have hM_real : (M : ℝ) ≤ (2 ^ 16 : ℝ) := by exact_mod_cast hM
        calc μ.real W ≤ ∑ p : Fin M × Fin 256, μ.real {ω | (q : ℝ) / 2 < |rowInner J (X p.1) p.2 ω|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _p : Fin M × Fin 256, (2 * Real.exp (-512)) :=
              Finset.sum_le_sum fun p _ => hwrap_row p.1 p.2
          _ = (M : ℝ) * 512 * Real.exp (-512) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; ring
          _ ≤ (2 ^ 16 : ℝ) * 512 * Real.exp (-512) := by
              nlinarith [Real.exp_pos (-512)]
      have h512_tiny : (2 ^ 16 : ℝ) * 512 * Real.exp (-512) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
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
        have h25 : (2 ^ 16 : ℝ) * 512 ≤ (1 / 4 : ℝ) * (25 : ℝ) ^ 128 := by
          have h1 : (25 : ℝ) ^ 7 ≤ (25 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          linarith [show (2 ^ 16 : ℝ) * 512 ≤ (1 / 4 : ℝ) * (25 : ℝ) ^ 7 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h25 (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ 128)
        have hsimp : (1 / 4 : ℝ) * (25 : ℝ) ^ 128 * (1 / 50 : ℝ) ^ 128 = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
          rw [mul_assoc, ← mul_pow]; norm_num
        linarith [mul_le_mul_of_nonneg_left he512 (by positivity : (0 : ℝ) ≤ (2 ^ 16 : ℝ) * 512)]
      have hX_pos : 0 < matSqNorm (fun k j => (X k j : ℝ)) := lt_of_lt_of_le (sq_pos_of_pos hθ) hX_long
      have hint_low := bin1Stage_integer_lower_tail_25 hJ X hX_pos
      calc μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 25 * θ ^ 2}
          ≤ μ.real ({ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
              25 * matSqNorm (fun k j => (X k j : ℝ))} ∪ W) := measureReal_mono hsub_tot
        _ ≤ μ.real {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
              25 * matSqNorm (fun k j => (X k j : ℝ))} + μ.real W := measureReal_union_le _ _
        _ ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) + (1 / 4 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) :=
            add_le_add hint_low (hW_le.trans h512_tiny)
        _ = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by ring

/-! ### 3. Full 2-Level Composed `Bin₁⁽²⁾` Modular Soundness (`≤ 2^{-128}`, `S_proj < 6×`) -/

/-- Exact 2-level composed `Bin₁⁽²⁾` projection `Π⁽²⁾ w = J₂ · (I_M ⊗ J₁) w ∈ ℤ^{256}`
for a vector `w : Fin (M * n) → ℤ` reshaped into `M` slices of length `n`. -/
def bin1TwoLevelApply {M n : ℕ}
    (J₁ : Matrix (Fin 256) (Fin n) ℤ) (J₂ : Matrix (Fin 256) (Fin (M * 256)) ℤ)
    (w : Fin (M * n) → ℤ) : Fin 256 → ℤ :=
  let v₁ : Fin (M * 256) → ℤ := fun idx =>
    let p := finProdFinEquiv.symm idx
    (J₁.mulVec (fun j => w (finProdFinEquiv (p.1, j)))) p.2
  J₂.mulVec v₁

/-- Local helper: any `IsChiMatrix J μ` is `AEMeasurable` as a `(Fin n → Fin m → ℤ)`-valued random variable. -/
private theorem aemeasurable_chiMatrix {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) : AEMeasurable (fun ω (i : Fin n) (j : Fin m) => J ω i j) μ := by
  have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
        fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
    rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
  refine aemeasurable_pi_lambda _ fun i => aemeasurable_pi_lambda _ fun j => ?_
  have heq : (fun ω => J ω i j) = fun ω => ⌊((J ω i j : ℤ) : ℝ)⌋ := funext fun ω => by simp
  rw [heq]
  exact hfloorMeas.comp_aemeasurable (hJ.entry (i, j)).aemeasurable

/-- **Theorem (Full 2-Level Composed `Bin₁⁽²⁾` Modular Soundness, 0 axioms, 0 `sorry`):**
For EVERY `1 ≤ M ≤ 2¹⁶`, EVERY `n ≥ 1`, EVERY modulus `q > 0` (odd or even!), independent
`J₁ ← Bin₁^{256 × n}` (`IsChiMatrix J₁ μ₁`) and `J₂ ← Bin₁^{256 × (M · 256)}` (`IsChiMatrix J₂ μ₂`),
EVERY `0 < θ ≤ q / 5120`, and EVERY balanced `w ∈ [-q/2, q/2]^{M · n}` with `θ ≤ ‖w‖₂`:
`(μ₁.prod μ₂).real {p | l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 25 * θ}
  ≤ 2^{-128}`. -/
theorem bin1_2level_modq_soundness {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M n q : ℕ} (hM : M ≤ 2 ^ 16) (hq : 0 < q)
    {J₁ : Ω₁ → Matrix (Fin 256) (Fin n) ℤ} (hJ₁ : IsChiMatrix J₁ μ₁)
    {J₂ : Ω₂ → Matrix (Fin 256) (Fin (M * 256)) ℤ} (hJ₂ : IsChiMatrix J₂ μ₂)
    (w : Fin (M * n) → ℤ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 5120)
    (hw_bal : ∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2)
    (hw_long : θ ≤ l2Norm w) :
    (μ₁.prod μ₂).real {p : Ω₁ × Ω₂ |
        l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 25 * θ} ≤
      (2 : ℝ) ^ (-(128 : ℤ)) := by
  -- Replace `J₁, J₂` by a.e.-equal measurable representatives `J₁', J₂'` so `prod_fixed_lower_tail_le` applies directly!
  have hJ₁_ae := aemeasurable_chiMatrix hJ₁
  have hJ₂_ae := aemeasurable_chiMatrix hJ₂
  let J₁' : Ω₁ → Fin 256 → Fin n → ℤ := hJ₁_ae.mk (fun ω i j => J₁ ω i j)
  let J₂' : Ω₂ → Fin 256 → Fin (M * 256) → ℤ := hJ₂_ae.mk (fun ω i j => J₂ ω i j)
  have hJ₁'_meas : Measurable J₁' := hJ₁_ae.measurable_mk
  have hJ₂'_meas : Measurable J₂' := hJ₂_ae.measurable_mk
  have hJ₁_eq : (fun ω => Matrix.of (J₁ ω)) =ᵐ[μ₁] fun ω => Matrix.of (J₁' ω) := by
    filter_upwards [hJ₁_ae.ae_eq_mk] with ω hω
    ext i j; exact congrFun (congrFun hω i) j
  have hJ₂_eq : (fun ω => Matrix.of (J₂ ω)) =ᵐ[μ₂] fun ω => Matrix.of (J₂' ω) := by
    filter_upwards [hJ₂_ae.ae_eq_mk] with ω hω
    ext i j; exact congrFun (congrFun hω i) j
  let X : Fin M → Fin n → ℤ := fun k j => w (finProdFinEquiv (k, j))
  have hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2 := fun k j => hw_bal (finProdFinEquiv (k, j))
  have hX_norm : matSqNorm (fun k j => (X k j : ℝ)) = sqNorm w := by
    unfold matSqNorm sqNorm
    rw [← Finset.sum_product']
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
  have hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ)) := by
    rw [hX_norm, ← l2Norm_sq]
    nlinarith [hw_long, hθ, l2Norm_nonneg w]
  -- Stage-1 intermediate vector (raw and centered-mod-`q`) defined from `J₁'`!
  let v1_raw : Ω₁ → (Fin (M * 256) → ℤ) := fun ω₁ idx =>
    let p := finProdFinEquiv.symm idx
    (Matrix.of (J₁' ω₁)).mulVec (X p.1) p.2
  let v1_mod : Ω₁ → (Fin (M * 256) → ℤ) := fun ω₁ idx => centeredMod q (v1_raw ω₁ idx)
  let E₁ : Ω₁ → ℝ := fun ω₁ => l2Norm (v1_mod ω₁)
  let E₂ : Ω₁ × Ω₂ → ℝ := fun p =>
    l2Norm (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i))
  -- Exact a.e. equality between the original event and `{p | E₂ p ≤ 25 * θ}`:
  have hProd_ae : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂),
      J₁ p.1 = Matrix.of (J₁' p.1) ∧ J₂ p.2 = Matrix.of (J₂' p.2) := by
    have h1 : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), Matrix.of (J₁ p.1) = Matrix.of (J₁' p.1) :=
      Measure.quasiMeasurePreserving_fst.ae hJ₁_eq
    have h2 : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), Matrix.of (J₂ p.2) = Matrix.of (J₂' p.2) :=
      Measure.quasiMeasurePreserving_snd.ae hJ₂_eq
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hevent_ae : {p : Ω₁ × Ω₂ | l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 25 * θ} =ᵐ[μ₁.prod μ₂]
      {p : Ω₁ × Ω₂ | E₂ p ≤ 25 * θ} := by
    filter_upwards [hProd_ae] with p ⟨hp1, hp2⟩
    apply propext
    change (l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 25 * θ) ↔
      (l2Norm (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i)) ≤ 25 * θ)
    rw [hp1, hp2]
  rw [measureReal_congr hevent_ae]
  -- Measurability of `E₁` and `E₂` directly by coordinates (fast, no matrix `DiscreteMeasurableSpace` synthesis!):
  have hJ₁'_coord : ∀ (i : Fin 256) (j : Fin n), Measurable (fun ω₁ => J₁' ω₁ i j) := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hJ₁'_meas)
  have hJ₂'_coord : ∀ (i : Fin 256) (idx : Fin (M * 256)), Measurable (fun ω₂ => J₂' ω₂ i idx) := fun i idx =>
    (measurable_pi_apply idx).comp ((measurable_pi_apply i).comp hJ₂'_meas)
  have hv1_raw_meas : ∀ idx : Fin (M * 256), Measurable (fun ω₁ => v1_raw ω₁ idx) := fun idx =>
    Finset.measurable_sum Finset.univ fun j _ => (hJ₁'_coord (finProdFinEquiv.symm idx).2 j).mul_const _
  have hE₁_meas : Measurable E₁ := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun idx _ => ?_)
    exact (Measurable.of_discrete (f := fun z : ℤ => ((centeredMod q z : ℤ) : ℝ) ^ 2)).comp (hv1_raw_meas idx)
  have hE₂_meas : Measurable E₂ := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ => ?_)
    have hcoord : Measurable (fun p : Ω₁ × Ω₂ => bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i) :=
      Finset.measurable_sum Finset.univ fun idx _ =>
        ((hJ₂'_coord i idx).comp measurable_snd).mul ((hv1_raw_meas idx).comp measurable_fst)
    exact (Measurable.of_discrete (f := fun z : ℤ => ((centeredMod q z : ℤ) : ℝ) ^ 2)).comp hcoord
  -- Stage 1 bound: `μ₁.real {ω₁ | E₁ ω₁ ≤ 5 * θ} ≤ (1 / 2) * 2^{-128}`!
  have h1 : μ₁.real {ω₁ | E₁ ω₁ ≤ 5 * θ} ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    have h1_ae : {ω₁ | E₁ ω₁ ≤ 5 * θ} =ᵐ[μ₁]
        {ω₁ | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) ≤ 25 * θ ^ 2} := by
      filter_upwards [hJ₁_eq] with ω₁ hω₁
      apply propext
      change (E₁ ω₁ ≤ 5 * θ) ↔
        (∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) ≤ 25 * θ ^ 2)
      have hsq_eq : sqNorm (v1_mod ω₁) =
          ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) := by
        unfold sqNorm
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun p : Fin M × Fin 256 => ((centeredMod q (projCoord J₁ (X p.1) p.2 ω₁) : ℤ) : ℝ) ^ 2)]
        · rw [Fintype.sum_prod_type]
        · intro idx
          have hJeq : Matrix.of (J₁' ω₁) = J₁ ω₁ := hω₁.symm
          simp [v1_mod, v1_raw, projCoord, proj, hJeq]
      constructor
      · intro hle
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hle 2
        rw [l2Norm_sq, hsq_eq] at h2
        linarith [show (5 * θ) ^ 2 = 25 * θ ^ 2 by ring]
      · intro hle
        change l2Norm (v1_mod ω₁) ≤ 5 * θ
        rw [l2Norm, Real.sqrt_le_left (by positivity : 0 ≤ 5 * θ), hsq_eq]
        linarith [show (5 * θ) ^ 2 = 25 * θ ^ 2 by ring]
    rw [measureReal_congr h1_ae]
    exact bin1Stage_modq_soundness_25 hM hq hJ₁ X hθ (by linarith) hX_bal hX_long
  -- Stage 2 bound: for EVERY `ω₁` with `5 * θ < E₁ ω₁`, `μ₂.real {ω₂ | E₂ (ω₁, ω₂) ≤ 25 * θ} ≤ (1 / 2) * 2^{-128}`!
  have h2 : ∀ ω₁, 5 * θ < E₁ ω₁ →
      μ₂.real {ω₂ | E₂ (ω₁, ω₂) ≤ 25 * θ} ≤ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro ω₁ hgt
    -- Rewrite via modular congruence (`centeredMod_sum_mul_centeredMod`) + `J₂' =ᵐ J₂` to single-slice Stage 2!
    let X₂ : Fin 1 → Fin (M * 256) → ℤ := fun _ => v1_mod ω₁
    have h2_ae : {ω₂ | E₂ (ω₁, ω₂) ≤ 25 * θ} =ᵐ[μ₂]
        {ω₂ | ∑ k : Fin 1, sqNorm (fun i => centeredMod q (projCoord J₂ (X₂ k) i ω₂)) ≤ 25 * (5 * θ) ^ 2} := by
      filter_upwards [hJ₂_eq] with ω₂ hω₂
      apply propext
      change (E₂ (ω₁, ω₂) ≤ 25 * θ) ↔
        (∑ k : Fin 1, sqNorm (fun i => centeredMod q (projCoord J₂ (X₂ k) i ω₂)) ≤ 25 * (5 * θ) ^ 2)
      simp only [E₂, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hvec : (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' ω₁)) (Matrix.of (J₂' ω₂)) w i)) =
          fun i => centeredMod q (projCoord J₂ (X₂ 0) i ω₂) := by
        funext i
        have hJ2eq : Matrix.of (J₂' ω₂) = J₂ ω₂ := hω₂.symm
        simp only [bin1TwoLevelApply, projCoord, proj, X₂, Matrix.mulVec, dotProduct, hJ2eq]
        exact (centeredMod_sum_mul_centeredMod Finset.univ q
          (fun idx => J₂ ω₂ i idx) (fun idx => v1_raw ω₁ idx)).symm
      rw [hvec]
      constructor
      · intro hle
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hle 2
        rw [l2Norm_sq] at h2
        linarith [show (25 * θ) ^ 2 = 25 * (5 * θ) ^ 2 by ring]
      · intro hle
        rw [l2Norm, Real.sqrt_le_left (by positivity : 0 ≤ 25 * θ)]
        linarith [show (25 * θ) ^ 2 = 25 * (5 * θ) ^ 2 by ring]
    rw [measureReal_congr h2_ae]
    have hX₂_bal : ∀ (k : Fin 1) (j : Fin (M * 256)), |(X₂ k j : ℝ)| ≤ (q : ℝ) / 2 :=
      fun _ j => abs_centeredMod_le_half_q hq (v1_raw ω₁ j)
    have hX₂_long : (5 * θ) ^ 2 ≤ matSqNorm (fun k j => (X₂ k j : ℝ)) := by
      have hmat : matSqNorm (fun k j => (X₂ k j : ℝ)) = sqNorm (v1_mod ω₁) := by
        unfold matSqNorm sqNorm; simp [X₂]
      rw [hmat, ← l2Norm_sq]
      nlinarith [hgt, hθ, l2Norm_nonneg (v1_mod ω₁)]
    exact bin1Stage_modq_soundness_25 (M := 1) (by norm_num) hq hJ₂ X₂
      (by positivity : 0 < 5 * θ) (by linarith) hX₂_bal hX₂_long
  -- Combine Stage 1 (`≤ (1/2) 2^{-128}`) and Stage 2 (`≤ (1/2) 2^{-128}`) via Tonelli (`prod_fixed_lower_tail_le`)!
  have htot := prod_fixed_lower_tail_le (μ₁ := μ₁) (μ₂ := μ₂)
    (E₁ := E₁) (E₂ := E₂) (t₁ := 5 * θ) (t₂ := 25 * θ)
    (ε₁ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)))
    (ε₂ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)))
    (by positivity) hE₁_meas hE₂_meas h1 h2
  exact htot.trans (by ring_nf; exact le_rfl)

/-- **2-Level Extraction Slack Arithmetic (`BIN1_2L_EXTRACTION_FACTOR = 6`):**
With verifier check `‖Π⁽²⁾ w‖₂² ≤ 136² β²` and soundness lower threshold `25 θ`,
the extracted witness satisfies `‖w‖₂ ≤ (136 / 25) β = 5.44 β < 6 β`. -/
theorem bin1_2level_extraction_factor_lt_6 :
    Real.sqrt (((136 * 136 : ℝ)) / ((25 * 25 : ℝ))) < 6 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### 4. 128-Nonce Rejection-Sampling Union-Bound Soundness (`BIN1_MAX_NONCE = 127`, `t = 23`, `S_proj < 6×`) -/

/-- Exact Chernoff constant at `t = 23` for the 128-nonce union bound:
`exp((23/10) * 23) * (5553/10000)^256 ≤ (1/512) * 2^{-128}` (exact LHS ≈ `2^{-140.94}`). -/
theorem bin1_256_chernoff_23_le :
    Real.exp ((23 / 10 : ℝ) * 23) * (5553 / 10000 : ℝ) ^ 256 ≤
      (1 / 512 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have heb := Real.exp_bound (x := (529 / 2560 : ℝ)) (by norm_num) (n := 6) (by norm_num)
  have hexp_q : Real.exp (529 / 2560 : ℝ) ≤ 1230 / 1000 := by
    have hle := (abs_sub_le_iff.mp heb).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hle
    norm_num at hle
    linarith
  have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hbase : Real.exp (529 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤ 97 / 100 := by
    have h1 : Real.exp (529 / 2560 : ℝ) * (5553 / 10000 : ℝ) ≤ (1230 / 1000) * (5553 / 10000) :=
      mul_le_mul_of_nonneg_right hexp_q (by norm_num)
    have h2 : Real.exp (529 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2 ≤
        (1230 / 1000) * (5553 / 10000) * (14143 / 10000) :=
      mul_le_mul h1 hsqrt2 (Real.sqrt_nonneg _) (by norm_num)
    linarith [show (1230 / 1000 : ℝ) * (5553 / 10000) * (14143 / 10000) ≤ 97 / 100 by norm_num]
  have hpow256 : (Real.exp (529 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 ≤
      (97 / 100 : ℝ) ^ 256 :=
    pow_le_pow_left₀ (by positivity) hbase 256
  have hlhs_eq : (Real.exp (529 / 2560 : ℝ) * (5553 / 10000 : ℝ) * Real.sqrt 2) ^ 256 =
      Real.exp ((23 / 10 : ℝ) * 23) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128 := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul]
    have h1 : ((256 : ℕ) : ℝ) * (529 / 2560 : ℝ) = (23 / 10 : ℝ) * 23 := by norm_num
    have h2 : Real.sqrt 2 ^ 256 = (2 : ℝ) ^ 128 := by
      rw [show (256 : ℕ) = 2 * 128 by rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    rw [h1, h2]
  have hrhs_num : (97 / 100 : ℝ) ^ 256 ≤ 1 / 512 := by
    have h16 : (97 / 100 : ℝ) ^ 16 ≤ 62 / 100 := by norm_num
    have h256 : ((97 / 100 : ℝ) ^ 16) ^ 16 ≤ (62 / 100 : ℝ) ^ 16 :=
      pow_le_pow_left₀ (by positivity) h16 16
    have h16b : (62 / 100 : ℝ) ^ 16 ≤ 1 / 512 := by norm_num
    rw [show (256 : ℕ) = 16 * 16 by rfl, pow_mul]
    linarith
  rw [hlhs_eq] at hpow256
  have hmul := hpow256.trans hrhs_num
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ 128 := by positivity
  have hinv : (2 : ℝ) ^ (-(128 : ℤ)) = ((2 : ℝ) ^ 128)⁻¹ := by norm_num
  rw [hinv]
  calc Real.exp ((23 / 10 : ℝ) * 23) * (5553 / 10000 : ℝ) ^ 256
      = (Real.exp ((23 / 10 : ℝ) * 23) * (5553 / 10000 : ℝ) ^ 256 * (2 : ℝ) ^ 128) *
          ((2 : ℝ) ^ 128)⁻¹ := by field_simp [hpos2.ne']
    _ ≤ (1 / 512 : ℝ) * ((2 : ℝ) ^ 128)⁻¹ := mul_le_mul_of_nonneg_right hmul (by positivity)

/-- **Stage-1 Kronecker Integer Lower Tail (`t = 23`, `≤ (1/512) * 2^{-128}`):**
For EVERY `M ≥ 1`, `n ≥ 1`, `J₁ ← Bin₁^{256 × n}`, and every `X : Fin M → Fin n → ℤ` with
`‖X‖_F² = ∑_k ‖X_k‖₂² > 0`:
`μ.real {ω | ∑ k : Fin M, sqNorm (proj J₁ (X k) ω) ≤ 23 * matSqNorm (fun k j => (X k j : ℝ))}
  ≤ (1 / 512) * 2^{-128}`. -/
theorem bin1Stage_integer_lower_tail_23 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n : ℕ} {J : Ω → Matrix (Fin 256) (Fin n) ℤ}
    (hJ : IsChiMatrix J μ) (X : Fin M → Fin n → ℤ)
    (hX : 0 < matSqNorm (fun k j => (X k j : ℝ))) :
    μ.real {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
        23 * matSqNorm (fun k j => (X k j : ℝ))} ≤
      (1 / 512 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  classical
  set lam : ℝ := 23 / 10
  set tot : ℝ := matSqNorm (fun k j => (X k j : ℝ))
  let s_k : Fin M → ℝ := fun k => sqNorm (X k)
  let p_k : Fin M → ℝ := fun k => s_k k / tot
  have htot_eq : ∑ k : Fin M, s_k k = tot := rfl
  have hp_nn : ∀ k, 0 ≤ p_k k := fun k => div_nonneg (sqNorm_nonneg (X k)) hX.le
  have hp_sum : ∑ k : Fin M, p_k k = 1 := by
    simp only [p_k, ← Finset.sum_div, htot_eq]
    exact div_self hX.ne'
  let S : Finset (Fin M) := Finset.univ.filter fun k => 0 < s_k k
  have hp_sumS : ∑ k ∈ S, p_k k = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have h0 : s_k k = 0 := le_antisymm hk (sqNorm_nonneg (X k))
    simp [p_k, h0]
  let u_k : Fin M → Fin n → ℝ := fun k j => (X k j : ℝ) / Real.sqrt (s_k k)
  have hu_unit : ∀ k ∈ S, ∑ j : Fin n, (u_k k j) ^ 2 = 1 := by
    intro k hk
    have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
    simp only [u_k, div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  let rowFn : (Fin n → ℝ) → ℝ := fun r =>
    Real.exp (-lam * ((∑ k : Fin M, (∑ j : Fin n, r j * (X k j : ℝ)) ^ 2) / tot))
  have hrowFn_meas : Measurable rowFn := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    refine (Finset.measurable_sum Finset.univ fun k _ => ?_).div_const tot
    exact (Finset.measurable_sum Finset.univ fun j _ =>
      (measurable_pi_apply j).mul measurable_const).pow_const 2
  have hRowReal : iIndepFun (fun i : Fin 256 => fun ω (j : Fin n) => ((J ω i j : ℤ) : ℝ)) μ :=
    Analytic.iIndepFun_blocks hJ.indep (fun p => (hJ.entry p).aemeasurable)
  let Z : Fin 256 → Ω → ℝ := fun i ω => rowFn (fun j => ((J ω i j : ℤ) : ℝ))
  have hZ_ind : iIndepFun Z μ := hRowReal.comp (fun _ => rowFn) (fun _ => hrowFn_meas)
  have hZ_ae : ∀ i : Fin 256, AEMeasurable (Z i) μ := fun i =>
    hrowFn_meas.comp_aemeasurable
      (aemeasurable_pi_lambda _ fun j => (hJ.entry (i, j)).aemeasurable)
  have hZ_nn : ∀ i ω, 0 ≤ Z i ω := fun i ω => (Real.exp_pos _).le
  have hZ_le1 : ∀ i ω, Z i ω ≤ 1 := fun i ω => by
    apply Real.exp_le_one_iff.mpr
    have hnum : 0 ≤ (∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX.le
    dsimp only [lam]; nlinarith
  have hprod_int : Integrable (fun ω => ∏ i : Fin 256, Z i ω) μ := by
    refine Integrable.mono' (integrable_const (1 : ℝ))
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => hZ_ae i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => hZ_nn i ω)]
    exact Finset.prod_le_one (fun i _ => hZ_nn i ω) (fun i _ => hZ_le1 i ω)
  have hrow_le : ∀ i : Fin 256, ∫ ω, Z i ω ∂μ ≤ 5553 / 10000 := by
    intro i
    have hjensen : ∀ ω, Z i ω ≤
        ∑ k ∈ S, p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) := by
      intro ω
      have harg : -lam * ((∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot) =
          ∑ k ∈ S, p_k k • (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) := by
        rw [Finset.sum_div, Finset.mul_sum]
        have hzero : ∀ k : Fin M, k ∉ S →
            -lam * ((∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2 / tot) = 0 := by
          intro k hk
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
          have hXk0 : ∀ j : Fin n, (X k j : ℝ) = 0 := fun j => by
            have hle : ((X k j : ℝ)) ^ 2 ≤ s_k k :=
              Finset.single_le_sum (f := fun j => ((X k j : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
            have : ((X k j : ℝ)) ^ 2 = 0 := le_antisymm (hle.trans hk) (sq_nonneg _)
            exact sq_eq_zero_iff.mp this
          simp [hXk0]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hzero k hk)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
        have hsq : 0 < Real.sqrt (s_k k) := Real.sqrt_pos.mpr hpos
        have hsum_eq : (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) =
            Real.sqrt (s_k k) * ∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [u_k]; field_simp [hsq.ne']
        rw [hsum_eq, mul_pow, Real.sq_sqrt hpos.le, smul_eq_mul]
        dsimp only [p_k]; ring
      change Real.exp (-lam * ((∑ k : Fin M, (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * (X k j : ℝ)) ^ 2) / tot)) ≤ _
      rw [harg]
      have hc := convexOn_exp.map_sum_le (fun k _ => hp_nn k) hp_sumS
        (fun k _ => Set.mem_univ (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2))
      simpa only [smul_eq_mul] using hc
    have hint_k : ∀ k ∈ S,
        Integrable (fun ω => p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2)) μ := by
      intro k _
      refine (Integrable.mono' (integrable_const (1 : ℝ)) ?_
        (Filter.Eventually.of_forall fun ω => by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_one_iff.mpr (by dsimp only [lam]; nlinarith [sq_nonneg (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j)]))).const_mul (p_k k)
      have hdot : AEMeasurable (fun ω => ∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hJ.entry (i, j)).aemeasurable.mul_const _
      exact (Real.continuous_exp.measurable.comp_aemeasurable
        ((hdot.pow_const 2).const_mul (-lam))).aestronglyMeasurable
    have hint_Zi : Integrable (Z i) μ :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hZ_ae i).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (hZ_nn i ω)]; exact hZ_le1 i ω)
    calc ∫ ω, Z i ω ∂μ
        ≤ ∫ ω, (∑ k ∈ S, p_k k * Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2)) ∂μ :=
          integral_mono hint_Zi (integrable_finsetSum S hint_k) hjensen
      _ = ∑ k ∈ S, p_k k * ∫ ω, Real.exp (-lam * (∑ j : Fin n, ((J ω i j : ℤ) : ℝ) * u_k k j) ^ 2) ∂μ := by
          rw [integral_finsetSum S hint_k]
          refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
      _ ≤ ∑ k ∈ S, p_k k * (5553 / 10000 : ℝ) :=
          Finset.sum_le_sum fun k hk =>
            mul_le_mul_of_nonneg_left (chi_row_laplace_le_5553 hJ (u_k k) (hu_unit k hk) i) (hp_nn k)
      _ = (∑ k ∈ S, p_k k) * (5553 / 10000 : ℝ) := (Finset.sum_mul S p_k _).symm
      _ = 5553 / 10000 := by rw [hp_sumS, one_mul]
  have hE_le : ∫ ω, (∏ i : Fin 256, Z i ω) ∂μ ≤ (5553 / 10000 : ℝ) ^ 256 := by
    rw [hZ_ind.integral_fun_prod_eq_prod_integral (fun i => (hZ_ae i).aestronglyMeasurable)]
    calc ∏ i : Fin 256, ∫ ω, Z i ω ∂μ
        ≤ ∏ _i : Fin 256, (5553 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun ω => hZ_nn i ω) (fun i _ => hrow_le i)
      _ = (5553 / 10000 : ℝ) ^ 256 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤ 23 * tot} ⊆
      {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hprod_exp : ∏ i : Fin 256, Z i ω =
        Real.exp (-lam * ((∑ k : Fin M, sqNorm (proj J (X k) ω)) / tot)) := by
      simp only [Z, rowFn, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]
      congr 3
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [sqNorm, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
    rw [hprod_exp]
    apply Real.exp_le_exp.mpr
    have hdiv : (∑ k : Fin M, sqNorm (proj J (X k) ω)) / tot ≤ 23 := (div_le_iff₀ hX).mpr hω
    dsimp only [lam]; linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun i _ => hZ_nn i ω)
    hprod_int (Real.exp (-lam * 23))
  have hprob : μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} ≤
      Real.exp (lam * 23) * (5553 / 10000 : ℝ) ^ 256 := by
    have hmul1 : Real.exp (-lam * 23) * Real.exp (lam * 23) = 1 := by
      rw [← Real.exp_add]; simp
    have hdiv : μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} ≤
        (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * 23) := by
      have h1 := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * 23)).le
      have h2 : Real.exp (-lam * 23) *
          μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} *
          Real.exp (lam * 23) =
          μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} := by
        calc _ = (Real.exp (-lam * 23) * Real.exp (lam * 23)) *
              μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω} := by ring
          _ = _ := by rw [hmul1, one_mul]
      linarith
    calc μ.real {ω | Real.exp (-lam * 23) ≤ ∏ i : Fin 256, Z i ω}
        ≤ (∫ ω, ∏ i : Fin 256, Z i ω ∂μ) * Real.exp (lam * 23) := hdiv
      _ ≤ (5553 / 10000 : ℝ) ^ 256 * Real.exp (lam * 23) :=
          mul_le_mul_of_nonneg_right hE_le (Real.exp_pos _).le
      _ = Real.exp (lam * 23) * (5553 / 10000 : ℝ) ^ 256 := mul_comm _ _
  exact (measureReal_mono hsub).trans (hprob.trans bin1_256_chernoff_23_le)

/-- **Stage-1 Kronecker Modular Soundness (`t = 23`, `≤ (1/256) * 2^{-128}`):**
For EVERY `M ≤ 2¹⁶`, EVERY modulus `q > 0`, EVERY `J ← Bin₁^{256 × n}`,
EVERY `0 < θ ≤ q / 1024`, and EVERY balanced `X : Fin M → Fin n → ℤ` with `θ² ≤ ‖X‖_F²`:
`μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ²}
  ≤ (1 / 256) * 2^{-128}`. -/
theorem bin1Stage_modq_soundness_23 {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n q : ℕ} (hM : M ≤ 2 ^ 16) (hq : 0 < q)
    {J : Ω → Matrix (Fin 256) (Fin n) ℤ} (hJ : IsChiMatrix J μ)
    (X : Fin M → Fin n → ℤ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 1024)
    (hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2)
    (hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ))) :
    μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ ^ 2} ≤
      (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let c : ℝ := (105 / 100 : ℝ) * θ
  have hc_pos : 0 < c := by positivity
  have hlift : ∀ k0 : Fin M,
      (∀ i : Fin 256, μ.real {ω | |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c} ≤ 1 / 2) →
      μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ ^ 2} ≤
        (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro k0 hrow
    have hsub : {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ ^ 2} ⊆
        {ω | (232 : ℝ) ≤ ∑ i : Fin 256,
          if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      have hsq : ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 ≤ 23 * θ ^ 2 := by
        have hk : sqNorm (fun i => centeredMod q (projCoord J (X k0) i ω)) ≤
            ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) :=
          Finset.single_le_sum (f := fun k => sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)))
            (fun k _ => sqNorm_nonneg _) (Finset.mem_univ k0)
        exact hk.trans hω
      by_contra hlt
      push Not at hlt
      have hgt24 : (24 : ℝ) < ∑ i : Fin 256,
          if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1 := by
        have htot : (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
            (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 256 := by
          rw [← Finset.sum_add_distrib]
          have h1 : ∀ i : Fin 256,
              (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (1 : ℝ) else 0) +
              (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) = 1 := fun i => by
            split_ifs <;> norm_num
          simp [h1]
        linarith
      let bad : Finset (Fin 256) := Finset.univ.filter fun i => ¬(|(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c)
      have hbad_eq : (∑ i : Fin 256, if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else 1) =
          (bad.card : ℝ) := by
        have : ∀ i : Fin 256, (if |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c then (0 : ℝ) else (1 : ℝ)) =
            if ¬(|(centeredMod q (projCoord J (X k0) i ω) : ℝ)| ≤ c) then (1 : ℝ) else 0 := fun i => by
          split_ifs <;> rfl
        simp [this, bad]
      rw [hbad_eq] at hgt24
      have hbad_nat : 25 ≤ bad.card := by
        have : (24 : ℕ) < bad.card := by exact_mod_cast hgt24
        omega
      have hlow : (25 : ℝ) * c ^ 2 ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 := by
        calc (25 : ℝ) * c ^ 2 ≤ (bad.card : ℝ) * c ^ 2 :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_nat) (sq_nonneg _)
          _ = ∑ _i ∈ bad, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i ∈ bad, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hci : c < |(centeredMod q (projCoord J (X k0) i ω) : ℝ)| := not_le.mp (Finset.mem_filter.mp hi).2
              rw [← sq_abs (centeredMod q (projCoord J (X k0) i ω) : ℝ)]
              exact pow_le_pow_left₀ hc_pos.le hci.le 2
          _ ≤ ∑ i : Fin 256, ((centeredMod q (projCoord J (X k0) i ω) : ℝ)) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
      have hc2 : (25 : ℝ) * c ^ 2 = (275625 / 10000 : ℝ) * θ ^ 2 := by dsimp only [c]; ring
      nlinarith [sq_pos_of_pos hθ]
    have hbin := binom_256_half_ge_232_le_256th (hJ.iIndepFun_projCoord (X k0))
      (aemeasurable_projCoord hJ (X k0)) (fun z => |(centeredMod q z : ℝ)| ≤ c) hrow
    exact (measureReal_mono hsub).trans hbin
  by_cases hR1 : ∃ k0 : Fin M, ∃ j0 : Fin n, 2 * c < |(X k0 j0 : ℝ)|
  · obtain ⟨k0, j0, hj0⟩ := hR1
    refine hlift k0 fun i => chi_peaked_perRow_le_half hq hJ (X k0) i j0 (hX_bal k0 j0) hj0
  · push Not at hR1
    by_cases hR2 : ∃ k0 : Fin M, (q : ℝ) / 64 < l2Norm (X k0)
    · obtain ⟨k0, hk0⟩ := hR2
      refine hlift k0 fun i => ?_
      have hinf : ∀ j : Fin n, Real.pi * (128 : ℝ) * |(X k0 j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
        intro j
        have h1 : |(X k0 j : ℝ)| ≤ 2 * c := hR1 k0 j
        have h2 : (128 : ℝ) * (2 * c) ≤ (q : ℝ) / 2 := by dsimp only [c]; linarith
        have h3 : Real.pi * (128 : ℝ) * |(X k0 j : ℝ)| ≤ Real.pi * ((q : ℝ) / 2) := by
          nlinarith [Real.pi_pos]
        rw [div_le_iff₀ hqpos]; linarith
      have hsmall : Real.pi * (128 : ℝ) * c / (q : ℝ) < Real.pi / 2 := by
        have h2 : (128 : ℝ) * c < (q : ℝ) / 4 := by dsimp only [c]; linarith
        rw [div_lt_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hfejer := chi_row_fejer_bound_sharp (L := 128) (by norm_num) hq J hJ (X k0) i hc_pos.le hinf hsmall
      have harg_le : Real.pi * (128 : ℝ) * c / (q : ℝ) ≤ 42 / 100 := by
        have hpi_lt : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
        have hc_le : 128 * c ≤ (13125 / 100000 : ℝ) * (q : ℝ) := by dsimp only [c]; linarith
        rw [div_le_iff₀ hqpos]; nlinarith [Real.pi_pos]
      have hcos_ge : (9 / 10 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) := by
        have h1 := Real.one_sub_sq_div_two_le_cos (x := Real.pi * (128 : ℝ) * c / (q : ℝ))
        have hsq : (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 ≤ (42 / 100 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) harg_le 2
        linarith
      have hcos2_ge : (81 / 100 : ℝ) ≤ Real.cos (Real.pi * (128 : ℝ) * c / (q : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9 / 10) hcos_ge 2
        linarith
      set a : ℝ := Real.pi ^ 2 * sqNorm (X k0) / (q : ℝ) ^ 2
      have ha_gt : Real.pi ^ 2 / 4096 < a := by
        have hsq_gt : ((q : ℝ) / 64) ^ 2 < sqNorm (X k0) := by
          rw [← l2Norm_sq]; exact pow_lt_pow_left₀ hk0 (by positivity) (by norm_num)
        dsimp only [a]
        rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
        have hpi2 : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
        nlinarith [show ((q : ℝ) / 64) ^ 2 = (q : ℝ) ^ 2 / 4096 by ring]
      have ha_pos : 0 < a := lt_trans (by positivity) ha_gt
      have hsum_le := fejer_gaussian_sum_le ha_pos 128
      have hsum_eq : (∑ u ∈ Finset.Ico (1 : ℕ) 128,
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm (X k0) / (q : ℝ) ^ 2))) =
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
      have hwrap_row : ∀ (k : Fin M) (i : Fin 256),
          μ.real {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} ≤ 2 * Real.exp (-512) := by
        intro k i
        by_cases hXk0 : sqNorm (X k) = 0
        · have hrow0 : ∀ ω, rowInner J (X k) i ω = 0 := fun ω => by
            unfold rowInner proj Matrix.mulVec dotProduct
            have h0 : ∀ j : Fin n, X k j = 0 := fun j => by
              have hle : ((X k j : ℝ)) ^ 2 ≤ sqNorm (X k) :=
                Finset.single_le_sum (f := fun j => ((X k j : ℝ)) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              have : ((X k j : ℝ)) ^ 2 = 0 := le_antisymm (hle.trans hXk0.le) (sq_nonneg _)
              exact Int.cast_eq_zero.mp (sq_eq_zero_iff.mp this)
            simp [h0]
          have hemp : {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} = ∅ := by
            ext ω; simp [hrow0 ω]; linarith
          rw [hemp, measureReal_empty]; positivity
        · have hpos_v : 0 < sqNorm (X k) := lt_of_le_of_ne (sqNorm_nonneg (X k)) (Ne.symm hXk0)
          have hsg := n0_rowSubgaussian μ J hJ (X k) i
          have htail_pos := hsg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
          have htail_neg := hsg.neg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
          have hsub_abs : {ω | (q : ℝ) / 2 < |rowInner J (X k) i ω|} ⊆
              {ω | (q : ℝ) / 2 ≤ rowInner J (X k) i ω} ∪ {ω | (q : ℝ) / 2 ≤ (-rowInner J (X k) i) ω} := by
            intro ω hω; simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hω ⊢
            rcases lt_abs.mp hω with h | h
            · exact Or.inl h.le
            · exact Or.inr h.le
          have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * (((sqNorm (X k)).toNNReal : ℝ≥0) : ℝ))) ≤
              Real.exp (-512) := by
            rw [Real.coe_toNNReal _ (sqNorm_nonneg (X k))]
            have hsq_le : sqNorm (X k) ≤ ((q : ℝ) / 64) ^ 2 := by
              rw [← l2Norm_sq]; exact pow_le_pow_left₀ (l2Norm_nonneg _) (hR2 k) 2
            apply Real.exp_le_exp.mpr
            have h1 : (512 : ℝ) * (2 * sqNorm (X k)) ≤ ((q : ℝ) / 2) ^ 2 := by nlinarith
            have h2 : (512 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) :=
              (le_div_iff₀ (by positivity)).mpr h1
            have hneg : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) := by ring
            linarith
          exact (measureReal_mono hsub_abs).trans
            ((measureReal_union_le _ _).trans (by linarith [htail_pos.trans hexp_le, htail_neg.trans hexp_le]))
      let W : Set Ω := ⋃ p : Fin M × Fin 256, {ω | (q : ℝ) / 2 < |rowInner J (X p.1) p.2 ω|}
      have hsub_tot : {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ ^ 2} ⊆
          {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤ 23 * matSqNorm (fun k j => (X k j : ℝ))} ∪ W := by
        intro ω hω
        by_cases hW : ω ∈ W
        · exact Or.inr hW
        · left
          simp only [Set.mem_setOf_eq] at hω ⊢
          have heq_sum : ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) =
              ∑ k : Fin M, sqNorm (proj J (X k) ω) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            unfold sqNorm
            refine Finset.sum_congr rfl fun i _ => ?_
            have hni : ¬((q : ℝ) / 2 < |rowInner J (X k) i ω|) := fun hc =>
              hW (Set.mem_iUnion.mpr ⟨(k, i), hc⟩)
            have habs := abs_centeredMod_eq_of_abs_le_half_q hq (le_of_not_gt hni)
            change ((centeredMod q (proj J (X k) ω i) : ℤ) : ℝ) ^ 2 = ((proj J (X k) ω i : ℤ) : ℝ) ^ 2
            rw [← sq_abs ((centeredMod q (proj J (X k) ω i) : ℤ) : ℝ), habs, sq_abs]
          rw [heq_sum] at hω
          nlinarith
      have hW_le : μ.real W ≤ (2 ^ 16 : ℝ) * 512 * Real.exp (-512) := by
        have hM_real : (M : ℝ) ≤ (2 ^ 16 : ℝ) := by exact_mod_cast hM
        calc μ.real W ≤ ∑ p : Fin M × Fin 256, μ.real {ω | (q : ℝ) / 2 < |rowInner J (X p.1) p.2 ω|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _p : Fin M × Fin 256, (2 * Real.exp (-512)) :=
              Finset.sum_le_sum fun p _ => hwrap_row p.1 p.2
          _ = (M : ℝ) * 512 * Real.exp (-512) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
                nsmul_eq_mul]; push_cast; ring
          _ ≤ (2 ^ 16 : ℝ) * 512 * Real.exp (-512) := by
              nlinarith [Real.exp_pos (-512)]
      have h512_tiny : (2 ^ 16 : ℝ) * 512 * Real.exp (-512) ≤ (1 / 512 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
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
        have h25 : (2 ^ 16 : ℝ) * 512 ≤ (1 / 512 : ℝ) * (25 : ℝ) ^ 128 := by
          have h1 : (25 : ℝ) ^ 8 ≤ (25 : ℝ) ^ 128 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          linarith [show (2 ^ 16 : ℝ) * 512 ≤ (1 / 512 : ℝ) * (25 : ℝ) ^ 8 by norm_num]
        have hmul := mul_le_mul_of_nonneg_right h25 (by positivity : (0 : ℝ) ≤ (1 / 50 : ℝ) ^ 128)
        have hsimp : (1 / 512 : ℝ) * (25 : ℝ) ^ 128 * (1 / 50 : ℝ) ^ 128 = (1 / 512 : ℝ) * (1 / 2 : ℝ) ^ 128 := by
          rw [mul_assoc, ← mul_pow]; norm_num
        linarith [mul_le_mul_of_nonneg_left he512 (by positivity : (0 : ℝ) ≤ (2 ^ 16 : ℝ) * 512)]
      have hX_pos : 0 < matSqNorm (fun k j => (X k j : ℝ)) := lt_of_lt_of_le (sq_pos_of_pos hθ) hX_long
      have hint_low := bin1Stage_integer_lower_tail_23 hJ X hX_pos
      calc μ.real {ω | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J (X k) i ω)) ≤ 23 * θ ^ 2}
          ≤ μ.real ({ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
              23 * matSqNorm (fun k j => (X k j : ℝ))} ∪ W) := measureReal_mono hsub_tot
        _ ≤ μ.real {ω | ∑ k : Fin M, sqNorm (proj J (X k) ω) ≤
              23 * matSqNorm (fun k j => (X k j : ℝ))} + μ.real W := measureReal_union_le _ _
        _ ≤ (1 / 512 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) + (1 / 512 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) :=
            add_le_add hint_low (hW_le.trans h512_tiny)
        _ = (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by ring

/-- **Single-trial 2-level `Bin₁⁽²⁾` modular soundness at `t = 23` (`≤ (1/128) * 2^{-128}`):**
provides exact 7-bit headroom for the 128-nonce rejection-sampling union bound (`BIN1_MAX_NONCE = 127`)
while preserving `BIN1_2L_EXTRACTION_FACTOR = 6` (`136 / 23 = 5.913 < 6`). -/
theorem bin1_2level_modq_soundness_23_128th {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M n q : ℕ} (hM : M ≤ 2 ^ 16) (hq : 0 < q)
    {J₁ : Ω₁ → Matrix (Fin 256) (Fin n) ℤ} (hJ₁ : IsChiMatrix J₁ μ₁)
    {J₂ : Ω₂ → Matrix (Fin 256) (Fin (M * 256)) ℤ} (hJ₂ : IsChiMatrix J₂ μ₂)
    (w : Fin (M * n) → ℤ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 5120)
    (hw_bal : ∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2)
    (hw_long : θ ≤ l2Norm w) :
    (μ₁.prod μ₂).real {p : Ω₁ × Ω₂ |
        l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 23 * θ} ≤
      (1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hJ₁_ae := aemeasurable_chiMatrix hJ₁
  have hJ₂_ae := aemeasurable_chiMatrix hJ₂
  let J₁' : Ω₁ → Fin 256 → Fin n → ℤ := hJ₁_ae.mk (fun ω i j => J₁ ω i j)
  let J₂' : Ω₂ → Fin 256 → Fin (M * 256) → ℤ := hJ₂_ae.mk (fun ω i j => J₂ ω i j)
  have hJ₁'_meas : Measurable J₁' := hJ₁_ae.measurable_mk
  have hJ₂'_meas : Measurable J₂' := hJ₂_ae.measurable_mk
  have hJ₁_eq : (fun ω => Matrix.of (J₁ ω)) =ᵐ[μ₁] fun ω => Matrix.of (J₁' ω) := by
    filter_upwards [hJ₁_ae.ae_eq_mk] with ω hω
    ext i j; exact congrFun (congrFun hω i) j
  have hJ₂_eq : (fun ω => Matrix.of (J₂ ω)) =ᵐ[μ₂] fun ω => Matrix.of (J₂' ω) := by
    filter_upwards [hJ₂_ae.ae_eq_mk] with ω hω
    ext i j; exact congrFun (congrFun hω i) j
  let X : Fin M → Fin n → ℤ := fun k j => w (finProdFinEquiv (k, j))
  have hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2 := fun k j => hw_bal (finProdFinEquiv (k, j))
  have hX_norm : matSqNorm (fun k j => (X k j : ℝ)) = sqNorm w := by
    unfold matSqNorm sqNorm
    rw [← Finset.sum_product']
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
  have hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ)) := by
    rw [hX_norm, ← l2Norm_sq]
    nlinarith [hw_long, hθ, l2Norm_nonneg w]
  let v1_raw : Ω₁ → (Fin (M * 256) → ℤ) := fun ω₁ idx =>
    let p := finProdFinEquiv.symm idx
    (Matrix.of (J₁' ω₁)).mulVec (X p.1) p.2
  let v1_mod : Ω₁ → (Fin (M * 256) → ℤ) := fun ω₁ idx => centeredMod q (v1_raw ω₁ idx)
  let E₁ : Ω₁ → ℝ := fun ω₁ => l2Norm (v1_mod ω₁)
  let E₂ : Ω₁ × Ω₂ → ℝ := fun p =>
    l2Norm (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i))
  have hProd_ae : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂),
      J₁ p.1 = Matrix.of (J₁' p.1) ∧ J₂ p.2 = Matrix.of (J₂' p.2) := by
    have h1 : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), Matrix.of (J₁ p.1) = Matrix.of (J₁' p.1) :=
      Measure.quasiMeasurePreserving_fst.ae hJ₁_eq
    have h2 : ∀ᵐ p : Ω₁ × Ω₂ ∂(μ₁.prod μ₂), Matrix.of (J₂ p.2) = Matrix.of (J₂' p.2) :=
      Measure.quasiMeasurePreserving_snd.ae hJ₂_eq
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hevent_ae : {p : Ω₁ × Ω₂ | l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 23 * θ} =ᵐ[μ₁.prod μ₂]
      {p : Ω₁ × Ω₂ | E₂ p ≤ 23 * θ} := by
    filter_upwards [hProd_ae] with p ⟨hp1, hp2⟩
    apply propext
    change (l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ p.1) (J₂ p.2) w i)) ≤ 23 * θ) ↔
      (l2Norm (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i)) ≤ 23 * θ)
    rw [hp1, hp2]
  rw [measureReal_congr hevent_ae]
  have hJ₁'_coord : ∀ (i : Fin 256) (j : Fin n), Measurable (fun ω₁ => J₁' ω₁ i j) := fun i j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hJ₁'_meas)
  have hJ₂'_coord : ∀ (i : Fin 256) (idx : Fin (M * 256)), Measurable (fun ω₂ => J₂' ω₂ i idx) := fun i idx =>
    (measurable_pi_apply idx).comp ((measurable_pi_apply i).comp hJ₂'_meas)
  have hv1_raw_meas : ∀ idx : Fin (M * 256), Measurable (fun ω₁ => v1_raw ω₁ idx) := fun idx =>
    Finset.measurable_sum Finset.univ fun j _ => (hJ₁'_coord (finProdFinEquiv.symm idx).2 j).mul_const _
  have hE₁_meas : Measurable E₁ := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun idx _ => ?_)
    exact (Measurable.of_discrete (f := fun z : ℤ => ((centeredMod q z : ℤ) : ℝ) ^ 2)).comp (hv1_raw_meas idx)
  have hE₂_meas : Measurable E₂ := by
    refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ => ?_)
    have hcoord : Measurable (fun p : Ω₁ × Ω₂ => bin1TwoLevelApply (Matrix.of (J₁' p.1)) (Matrix.of (J₂' p.2)) w i) :=
      Finset.measurable_sum Finset.univ fun idx _ =>
        ((hJ₂'_coord i idx).comp measurable_snd).mul ((hv1_raw_meas idx).comp measurable_fst)
    exact (Measurable.of_discrete (f := fun z : ℤ => ((centeredMod q z : ℤ) : ℝ) ^ 2)).comp hcoord
  have h1 : μ₁.real {ω₁ | E₁ ω₁ ≤ Real.sqrt 23 * θ} ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    have h1_ae : {ω₁ | E₁ ω₁ ≤ Real.sqrt 23 * θ} =ᵐ[μ₁]
        {ω₁ | ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) ≤ 23 * θ ^ 2} := by
      filter_upwards [hJ₁_eq] with ω₁ hω₁
      apply propext
      change (E₁ ω₁ ≤ Real.sqrt 23 * θ) ↔
        (∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) ≤ 23 * θ ^ 2)
      have hsq_eq : sqNorm (v1_mod ω₁) =
          ∑ k : Fin M, sqNorm (fun i => centeredMod q (projCoord J₁ (X k) i ω₁)) := by
        unfold sqNorm
        rw [Fintype.sum_equiv finProdFinEquiv.symm _
          (fun p : Fin M × Fin 256 => ((centeredMod q (projCoord J₁ (X p.1) p.2 ω₁) : ℤ) : ℝ) ^ 2)]
        · rw [Fintype.sum_prod_type]
        · intro idx
          have hJeq : Matrix.of (J₁' ω₁) = J₁ ω₁ := hω₁.symm
          simp [v1_mod, v1_raw, projCoord, proj, hJeq]
      have hsq23 : (Real.sqrt 23 * θ) ^ 2 = 23 * θ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      constructor
      · intro hle
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hle 2
        rw [l2Norm_sq, hsq_eq, hsq23] at h2
        exact h2
      · intro hle
        change l2Norm (v1_mod ω₁) ≤ Real.sqrt 23 * θ
        rw [l2Norm, Real.sqrt_le_left (by positivity : 0 ≤ Real.sqrt 23 * θ), hsq_eq, hsq23]
        exact hle
    rw [measureReal_congr h1_ae]
    exact bin1Stage_modq_soundness_23 hM hq hJ₁ X hθ (by linarith) hX_bal hX_long
  have h2 : ∀ ω₁, Real.sqrt 23 * θ < E₁ ω₁ →
      μ₂.real {ω₂ | E₂ (ω₁, ω₂) ≤ 23 * θ} ≤ (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)) := by
    intro ω₁ hgt
    let X₂ : Fin 1 → Fin (M * 256) → ℤ := fun _ => v1_mod ω₁
    have h2_ae : {ω₂ | E₂ (ω₁, ω₂) ≤ 23 * θ} =ᵐ[μ₂]
        {ω₂ | ∑ k : Fin 1, sqNorm (fun i => centeredMod q (projCoord J₂ (X₂ k) i ω₂)) ≤ 23 * (Real.sqrt 23 * θ) ^ 2} := by
      filter_upwards [hJ₂_eq] with ω₂ hω₂
      apply propext
      change (E₂ (ω₁, ω₂) ≤ 23 * θ) ↔
        (∑ k : Fin 1, sqNorm (fun i => centeredMod q (projCoord J₂ (X₂ k) i ω₂)) ≤ 23 * (Real.sqrt 23 * θ) ^ 2)
      simp only [E₂, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
      have hvec : (fun i => centeredMod q (bin1TwoLevelApply (Matrix.of (J₁' ω₁)) (Matrix.of (J₂' ω₂)) w i)) =
          fun i => centeredMod q (projCoord J₂ (X₂ 0) i ω₂) := by
        funext i
        have hJ2eq : Matrix.of (J₂' ω₂) = J₂ ω₂ := hω₂.symm
        simp only [bin1TwoLevelApply, projCoord, proj, X₂, Matrix.mulVec, dotProduct, hJ2eq]
        exact (centeredMod_sum_mul_centeredMod Finset.univ q
          (fun idx => J₂ ω₂ i idx) (fun idx => v1_raw ω₁ idx)).symm
      rw [hvec]
      have hsq23 : 23 * (Real.sqrt 23 * θ) ^ 2 = (23 * θ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [hsq23]
      constructor
      · intro hle
        have h2 := pow_le_pow_left₀ (l2Norm_nonneg _) hle 2
        rwa [l2Norm_sq] at h2
      · intro hle
        rwa [l2Norm, Real.sqrt_le_left (by positivity : 0 ≤ 23 * θ)]
    rw [measureReal_congr h2_ae]
    have hX₂_bal : ∀ (k : Fin 1) (j : Fin (M * 256)), |(X₂ k j : ℝ)| ≤ (q : ℝ) / 2 :=
      fun _ j => abs_centeredMod_le_half_q hq (v1_raw ω₁ j)
    have hX₂_long : (Real.sqrt 23 * θ) ^ 2 ≤ matSqNorm (fun k j => (X₂ k j : ℝ)) := by
      have hmat : matSqNorm (fun k j => (X₂ k j : ℝ)) = sqNorm (v1_mod ω₁) := by
        unfold matSqNorm sqNorm; simp [X₂]
      rw [hmat, ← l2Norm_sq]
      have hgt' : Real.sqrt 23 * θ ≤ l2Norm (v1_mod ω₁) := hgt.le
      exact pow_le_pow_left₀ (by positivity) hgt' 2
    have hsqrt23_le5 : Real.sqrt 23 ≤ 5 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hθ₂_le : Real.sqrt 23 * θ ≤ (q : ℝ) / 1024 := by nlinarith
    exact bin1Stage_modq_soundness_23 (M := 1) (by norm_num) hq hJ₂ X₂
      (by positivity : 0 < Real.sqrt 23 * θ) hθ₂_le hX₂_bal hX₂_long
  have htot := prod_fixed_lower_tail_le (μ₁ := μ₁) (μ₂ := μ₂)
    (E₁ := E₁) (E₂ := E₂) (t₁ := Real.sqrt 23 * θ) (t₂ := 23 * θ)
    (ε₁ := (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)))
    (ε₂ := (1 / 256 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ)))
    (by positivity) hE₁_meas hE₂_meas h1 h2
  exact htot.trans (by ring_nf; exact le_rfl)

/-- **128-Nonce Rejection-Sampling Union-Bound Soundness for `Bin₁⁽²⁾` (`BIN1_MAX_NONCE = 127`):**
For ANY family of 128 projection pairs `(J₁^{(k)}, J₂^{(k)})_{k ∈ Fin 128}` whose marginals are
independent `Bin₁` matrices (no cross-nonce independence assumption is required!), the probability
that ANY nonce `k ∈ {0, ..., 127}` compresses a balanced vector `w` with `‖w‖₂ ≥ θ` below `23 θ`
modulo `q` is at most `2^{-128}`. -/
theorem bin1_2level_modq_soundness_128nonce {Ω₁ Ω₂ : Type} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {M n q : ℕ} (hM : M ≤ 2 ^ 16) (hq : 0 < q)
    {J₁ : Fin 128 → Ω₁ → Matrix (Fin 256) (Fin n) ℤ}
    (hJ₁ : ∀ k : Fin 128, IsChiMatrix (J₁ k) μ₁)
    {J₂ : Fin 128 → Ω₂ → Matrix (Fin 256) (Fin (M * 256)) ℤ}
    (hJ₂ : ∀ k : Fin 128, IsChiMatrix (J₂ k) μ₂)
    (w : Fin (M * n) → ℤ) {θ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 5120)
    (hw_bal : ∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2)
    (hw_long : θ ≤ l2Norm w) :
    (μ₁.prod μ₂).real (⋃ k : Fin 128, {p : Ω₁ × Ω₂ |
        l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ k p.1) (J₂ k p.2) w i)) ≤ 23 * θ}) ≤
      (2 : ℝ) ^ (-(128 : ℤ)) := by
  calc (μ₁.prod μ₂).real (⋃ k : Fin 128, {p : Ω₁ × Ω₂ |
          l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ k p.1) (J₂ k p.2) w i)) ≤ 23 * θ})
      ≤ ∑ k : Fin 128, (μ₁.prod μ₂).real {p : Ω₁ × Ω₂ |
          l2Norm (fun i => centeredMod q (bin1TwoLevelApply (J₁ k p.1) (J₂ k p.2) w i)) ≤ 23 * θ} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin 128, ((1 / 128 : ℝ) * (2 : ℝ) ^ (-(128 : ℤ))) :=
        Finset.sum_le_sum fun k _ =>
          bin1_2level_modq_soundness_23_128th hM hq (hJ₁ k) (hJ₂ k) w hθ hθq hw_bal hw_long
    _ = (2 : ℝ) ^ (-(128 : ℤ)) := by simp

/-- **128-Nonce 2-Level Extraction Slack Arithmetic (`BIN1_2L_EXTRACTION_FACTOR = 6`):**
With `BIN1_MAX_NONCE = 127` (`t = 23`), verifier check `‖Π⁽²⁾ w‖₂² ≤ 136² β²` implies
`‖w‖₂ ≤ (136 / 23) β ≈ 5.913 β < 6 β`. -/
theorem bin1_2level_extraction_factor_23_lt_6 :
    Real.sqrt (((136 * 136 : ℝ)) / ((23 * 23 : ℝ))) < 6 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

end Talon.ComposedBin1Modular
