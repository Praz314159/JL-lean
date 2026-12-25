/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Talon.AsymptoticJL
import Talon.KaneNelson
import Talon.KaneNelsonCase1
import Talon.KaneNelsonUpperTail

/-!
# Asymptotic CLT-free scaling for block-sparse `KN(s, 32, M)` (0 axioms, 0 `sorry`)

Machine-checked proof of **Theorem A.8**: for every `κ ∈ (0, 1)`, every modulus `q > 0`,
and every dimension `m : ℕ`, setting `s = max 2 ⌈log₂(1/κ)⌉` (`n = 32 s` rows),
`α = √(s / 2)`, `β = 2√s`, and `b = 1350√s`, any block-sparse Kane–Nelson projection
`Π ← KN(s, 32, m)` satisfies both:
1. **Two-sided integer norm preservation:** for every nonzero `w : Fin m → ℤ`,
   `Pr[‖Π w‖₂ / ‖w‖₂ ∉ [α, β]] ≤ κ`.
2. **Modular soundness:** for every `0 < θ ≤ q / b` and every balanced `w ∈ [-q/2, q/2]^m`
   with `θ ≤ ‖w‖₂` (including the even-`q` endpoint `|w j| = q / 2`),
   `Pr[‖Π w mod q‖₂ ≤ α θ] ≤ κ`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.AsymptoticKN

open Talon.KaneNelson Talon.Asymptotic

/-! ### 1. General-`s` two-sided integer tails for `B = 32` Kane–Nelson matrices -/

/-- **General-`s` integer upper tail for `KN(s, 32, m)` (`β = 2√s`):**
`Pr[2√s · ‖w‖₂ < ‖Π w‖₂] ≤ (exp(-8) · (29 / 25)^32)^s`. -/
theorem kn_integer_upper_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s m : ℕ}
    {h : Fin s → Fin m → Ω → Fin 32} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | 2 * Real.sqrt (s : ℝ) * l2Norm w < knMatrixL2Norm h σ w ω} ≤
      (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  have hscale : ∀ b : Fin s, ∀ ω : Ω,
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
  let f : Fin s → Ω → ℝ := fun b ω => Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)
  have hf_meas : ∀ b : Fin s, Measurable (f b) := fun b => by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    unfold knBlockEnergy knBlockCoordR
    exact Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun j _ =>
      (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
        (((hM.block b).hash_unif j).measurable.prodMk ((hM.block b).sign_rad j).measurable)).pow_const 2
  have hf_ind : iIndepFun f μ :=
    (hM.iIndepFun_energy u).comp (fun _ x => Real.exp (2 * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hf_le : ∀ b : Fin s, ∫ ω, f b ω ∂μ ≤ (29 / 25 : ℝ) ^ 32 :=
    fun b => ((hM.block b).exp_two_energy_integrable_and_le_32 u hu).2
  have hprod_int : Integrable (fun ω => ∏ b : Fin s, f b ω) μ := by
    let U : ℝ := ∑ j : Fin m, |u j|
    let C_blk : ℝ := Real.exp (2 * (32 * U ^ 2))
    refine Integrable.of_bound (Finset.measurable_prod _ fun b _ => hf_meas b).aestronglyMeasurable
      (C_blk ^ s) ?_
    have hae_all : ∀ᵐ ω ∂μ, ∀ (b : Fin s) (j : Fin m), σ b j ω = -1 ∨ σ b j ω = 1 :=
      ae_all_iff.mpr fun b => ae_all_iff.mpr fun j => ((hM.block b).sign_rad j).mem
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun _ _ => Real.exp_pos _)]
    have hblk_le : ∀ b : Fin s, f b ω ≤ C_blk := by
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
    calc ∏ b : Fin s, f b ω
        ≤ ∏ _b : Fin s, C_blk := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun b _ => hblk_le b
      _ = C_blk ^ s := by simp [Finset.prod_const]
  have hprod_le : ∫ ω, (∏ b : Fin s, f b ω) ∂μ ≤ ((29 / 25 : ℝ) ^ 32) ^ s := by
    rw [hf_ind.integral_fun_prod_eq_prod_integral (fun b => (hf_meas b).aestronglyMeasurable)]
    calc ∏ b : Fin s, ∫ ω, f b ω ∂μ
        ≤ ∏ _b : Fin s, (29 / 25 : ℝ) ^ 32 :=
          Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun b _ => hf_le b
      _ = ((29 / 25 : ℝ) ^ 32) ^ s := by simp [Finset.prod_const]
  have hsub : {ω | 2 * Real.sqrt (s : ℝ) * l2Norm w < knMatrixL2Norm h σ w ω} ⊆
      {ω | Real.exp (8 * (s : ℝ)) ≤ ∏ b : Fin s, f b ω} := by
    intro ω hω
    change Real.exp (8 * (s : ℝ)) ≤ ∏ b : Fin s, Real.exp (2 * knBlockEnergy (h b) (σ b) u ω)
    rw [← Real.exp_sum, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have hnn_lhs : 0 ≤ 2 * Real.sqrt (s : ℝ) * l2Norm w := by positivity
    have hsum_nn : 0 ≤ ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (2 * Real.sqrt (s : ℝ) * l2Norm w) ^ 2 ≤ (knMatrixL2Norm h σ w ω) ^ 2 := by
      have h1 : 2 * Real.sqrt (s : ℝ) * l2Norm w < knMatrixL2Norm h σ w ω := hω
      nlinarith [h1, hnn_lhs, Real.sqrt_nonneg (∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω)]
    rw [knMatrixL2Norm, Real.sq_sqrt hsum_nn, mul_pow, mul_pow,
      Real.sq_sqrt (Nat.cast_nonneg s), l2Norm_sq] at hsq
    have hrew : ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω =
        sqNorm w * ∑ b : Fin s, knBlockEnergy (h b) (σ b) u ω := by
      simp_rw [hscale, ← Finset.mul_sum]
    rw [hrew] at hsq
    have h4s : 4 * (s : ℝ) ≤ ∑ b : Fin s, knBlockEnergy (h b) (σ b) u ω := by
      nlinarith [hsq, hsq_pos]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (8 * (s : ℝ)))
  have hpos : 0 < Real.exp (8 * (s : ℝ)) := Real.exp_pos _
  have hdiv : μ.real {ω | 2 * Real.sqrt (s : ℝ) * l2Norm w < knMatrixL2Norm h σ w ω} ≤
      ((29 / 25 : ℝ) ^ 32) ^ s / Real.exp (8 * (s : ℝ)) := by
    rw [le_div_iff₀' hpos]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans hprod_le)
  have hpow : ((29 / 25 : ℝ) ^ 32) ^ s / Real.exp (8 * (s : ℝ)) =
      (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s := by
    rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rwa [hpow] at hdiv

/-- **General-`s` integer lower tail for `KN(s, 32, m)` (`α = √(s / 2)`):**
`Pr[‖Π w‖₂ ≤ √(s / 2) · ‖w‖₂] ≤ (exp(5 / 2) · (269 / 10000))^s`. -/
theorem kn_integer_lower_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s m : ℕ}
    {h : Fin s → Fin m → Ω → Fin 32} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt ((s : ℝ) / 2) * l2Norm w} ≤
      (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  have hscale : ∀ b : Fin s, ∀ ω : Ω,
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
  let f : Fin s → Ω → ℝ := fun b ω => Real.exp (-5 * knBlockEnergy (h b) (σ b) u ω)
  have hf_meas : ∀ b : Fin s, Measurable (f b) := fun b => by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    unfold knBlockEnergy knBlockCoordR
    exact Finset.measurable_sum _ fun r _ => (Finset.measurable_sum _ fun j _ =>
      (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
        (((hM.block b).hash_unif j).measurable.prodMk ((hM.block b).sign_rad j).measurable)).pow_const 2
  have hf_ind : iIndepFun f μ :=
    (hM.iIndepFun_energy u).comp (fun _ x => Real.exp (-5 * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hf_le : ∀ b : Fin s, ∫ ω, f b ω ∂μ ≤ 269 / 10000 :=
    fun b => (hM.block b).exp_neg_five_integral_le_32 u hu
  have hprod_int : Integrable (fun ω => ∏ b : Fin s, f b ω) μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun b _ => hf_meas b).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun b _ =>
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ knBlockEnergy (h b) (σ b) u ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith)
  have hprod_le : ∫ ω, (∏ b : Fin s, f b ω) ∂μ ≤ (269 / 10000 : ℝ) ^ s := by
    rw [hf_ind.integral_fun_prod_eq_prod_integral (fun b => (hf_meas b).aestronglyMeasurable)]
    calc ∏ b : Fin s, ∫ ω, f b ω ∂μ
        ≤ ∏ _b : Fin s, (269 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun b _ => hf_le b
      _ = (269 / 10000 : ℝ) ^ s := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt ((s : ℝ) / 2) * l2Norm w} ⊆
      {ω | Real.exp (-(5 / 2 : ℝ) * (s : ℝ)) ≤ ∏ b : Fin s, f b ω} := by
    intro ω hω
    change Real.exp (-(5 / 2 : ℝ) * (s : ℝ)) ≤
      ∏ b : Fin s, Real.exp (-5 * knBlockEnergy (h b) (σ b) u ω)
    rw [← Real.exp_sum, ← Finset.mul_sum]
    refine Real.exp_le_exp.mpr ?_
    have hsum_nn : 0 ≤ ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq : (knMatrixL2Norm h σ w ω) ^ 2 ≤ (Real.sqrt ((s : ℝ) / 2) * l2Norm w) ^ 2 := by
      have h1 : knMatrixL2Norm h σ w ω ≤ Real.sqrt ((s : ℝ) / 2) * l2Norm w := hω
      have hnn : 0 ≤ knMatrixL2Norm h σ w ω := Real.sqrt_nonneg _
      nlinarith [h1, hnn]
    rw [knMatrixL2Norm, Real.sq_sqrt hsum_nn, mul_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2), l2Norm_sq] at hsq
    have hrew : ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω =
        sqNorm w * ∑ b : Fin s, knBlockEnergy (h b) (σ b) u ω := by
      simp_rw [hscale, ← Finset.mul_sum]
    rw [hrew] at hsq
    have hhalf : ∑ b : Fin s, knBlockEnergy (h b) (σ b) u ω ≤ (s : ℝ) / 2 := by
      nlinarith [hsq, hsq_pos]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (-(5 / 2 : ℝ) * (s : ℝ)))
  have hpos : 0 < Real.exp (-(5 / 2 : ℝ) * (s : ℝ)) := Real.exp_pos _
  have hdiv : μ.real {ω | knMatrixL2Norm h σ w ω ≤ Real.sqrt ((s : ℝ) / 2) * l2Norm w} ≤
      (269 / 10000 : ℝ) ^ s / Real.exp (-(5 / 2 : ℝ) * (s : ℝ)) := by
    rw [le_div_iff₀' hpos]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans hprod_le)
  have hpow : (269 / 10000 : ℝ) ^ s / Real.exp (-(5 / 2 : ℝ) * (s : ℝ)) =
      (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s := by
    rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rwa [hpow] at hdiv

/-! ### 2. Per-block Peaked (including even-`q` endpoint) and sharp Spread Fejér bounds -/

/-- Deterministic pigeonhole for Peaked blocks, valid up to the even-`q` endpoint `|w₀| ≤ q / 2`. -/
theorem knBlock_at_most_one_row_le {B q : ℕ} (hq : 0 < q) (v : Fin B → ℤ) {w₀ : ℤ} {c : ℝ}
    (hw_le : |(w₀ : ℝ)| ≤ (q : ℝ) / 2) (hw_gt : 2 * c < |(w₀ : ℝ)|)
    {r₁ r₂ : Fin B} {s₁ s₂ : ℤ} (hs₁ : s₁ = -1 ∨ s₁ = 1)
    (h₁ : ∀ r', |(centeredMod q (v r' + if r' = r₁ then s₁ * w₀ else 0) : ℝ)| ≤ c)
    (h₂ : ∀ r', |(centeredMod q (v r' + if r' = r₂ then s₂ * w₀ else 0) : ℝ)| ≤ c) :
    r₁ = r₂ := by
  by_contra hne
  have hrow1_from_1 := h₁ r₁
  simp only [↓reduceIte] at hrow1_from_1
  have hrow1_from_2 := h₂ r₁
  simp only [hne, ↓reduceIte, add_zero] at hrow1_from_2
  have hdiff : (v r₁ + s₁ * w₀) - v r₁ = s₁ * w₀ := by ring
  have hsub := abs_centeredMod_sub_le hq (v r₁ + s₁ * w₀) (v r₁)
  rw [hdiff] at hsub
  have hsw_abs : |((s₁ * w₀ : ℤ) : ℝ)| = |(w₀ : ℝ)| := by
    rcases hs₁ with rfl | rfl <;> simp
  have hsw_le : |((s₁ * w₀ : ℤ) : ℝ)| ≤ (q : ℝ) / 2 := by rwa [hsw_abs]
  rw [abs_centeredMod_eq_of_abs_le_half_q hq hsw_le, hsw_abs] at hsub
  linarith

/-- **Peaked per-block bound (`≤ 1 / B`), valid for all `q > 0` including `|w j₀| = q / 2`.** -/
theorem knBlock_peaked_perBlock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m q : ℕ} (hq : 0 < q)
    {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (w : Fin m → ℤ) (j0 : Fin m) {c : ℝ}
    (hw_le : |(w j0 : ℝ)| ≤ (q : ℝ) / 2) (hw_gt : 2 * c < |(w j0 : ℝ)|) :
    μ.real {ω | knBlockModL2Norm h σ w q ω ≤ c} ≤ 1 / (B : ℝ) := by
  classical
  have hsub_all : {ω | knBlockModL2Norm h σ w q ω ≤ c} ⊆
      {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} := by
    intro ω hω r
    have hsq_r : ((centeredMod q (knBlockCoord h σ w r ω) : ℤ) : ℝ) ^ 2 ≤
        sqNorm (fun r' => centeredMod q (knBlockCoord h σ w r' ω)) := by
      unfold sqNorm
      exact Finset.single_le_sum (f := fun r' : Fin B => ((centeredMod q (knBlockCoord h σ w r' ω) : ℤ) : ℝ) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ r)
    have hnorm_le : |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ knBlockModL2Norm h σ w q ω := by
      unfold knBlockModL2Norm l2Norm
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq_r
    exact hnorm_le.trans hω
  refine (measureReal_mono hsub_all).trans ?_
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · have hempty : {ω | ∀ r : Fin 0, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} = ∅ := by
      ext ω; exact Fin.elim0 (h j0 ω)
    rw [hempty, measureReal_empty]; norm_num
  let rest : Ω → (Fin B → ℤ) := fun ω r =>
    ∑ j ∈ Finset.univ.erase j0, if h j ω = r then σ j ω * w j else 0
  let aux : Ω → (Fin B → ℤ) × ℤ := fun ω => (rest ω, σ j0 ω)
  let good : (Fin B → ℤ) × ℤ → Fin B → Prop := fun p r =>
    ∀ r' : Fin B, |(centeredMod q (p.1 r' + if r' = r then p.2 * w j0 else 0) : ℝ)| ≤ c
  let pick : (Fin B → ℤ) × ℤ → Fin B := fun p =>
    if hex : ∃ r : Fin B, good p r then Classical.choose hex else ⟨0, hBpos⟩
  have hsub_ae : ∀ᵐ ω ∂μ,
      (∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c) →
        h j0 ω = pick (aux ω) := by
    filter_upwards [(hB.sign_rad j0).mem] with ω hσω hall
    have hsplit : ∀ r' : Fin B,
        knBlockCoord h σ w r' ω = rest ω r' + if r' = h j0 ω then σ j0 ω * w j0 else 0 := by
      intro r'
      unfold knBlockCoord rest
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), add_comm]
      congr 1
      by_cases heq : h j0 ω = r'
      · simp [heq]
      · simp [heq, Ne.symm heq]
    have hgood_self : good (aux ω) (h j0 ω) := by
      intro r'; simpa [aux, ← hsplit r'] using hall r'
    have hex : ∃ r : Fin B, good (aux ω) r := ⟨h j0 ω, hgood_self⟩
    have hgood_pick : good (aux ω) (pick (aux ω)) := by
      simp only [pick, dif_pos hex]
      exact Classical.choose_spec hex
    exact knBlock_at_most_one_row_le hq (rest ω) hw_le hw_gt hσω hgood_self hgood_pick
  have hstep1 : μ.real {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} ≤
      μ.real {ω | h j0 ω = pick (aux ω)} := by
    simp only [measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsub_ae] with ω hω hgood
    exact hω hgood
  have hunion : {ω | h j0 ω = pick (aux ω)} =
      ⋃ r : Fin B, ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun heq => ⟨pick (aux ω), heq, rfl⟩, fun ⟨r, h1, h2⟩ => h1.trans h2.symm⟩
  have hRestMeas : Measurable rest := by
    refine measurable_pi_lambda _ fun r => Finset.measurable_sum _ fun j _ => ?_
    exact (Measurable.of_discrete (f := fun p : Fin B × ℤ => if p.1 = r then p.2 * w j else 0)).comp
      ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable)
  have hInd_pick : IndepFun (h j0) (fun ω => pick (aux ω)) μ := by
    let ψ : ({j : Fin m // j ≠ j0} → Fin B) × (Fin m → ℤ) → Fin B := fun p =>
      pick (fun r => ∑ j ∈ (Finset.univ.erase j0).attach,
        if p.1 ⟨j.1, (Finset.mem_erase.mp j.2).1⟩ = r then p.2 j.1 * w j.1 else 0, p.2 j0)
    have hcomp := (hB.indep_hash_rest j0).comp measurable_id (Measurable.of_discrete (f := ψ))
    have hEq : (fun ω => ψ (fun j : {j : Fin m // j ≠ j0} => h j ω, fun j : Fin m => σ j ω)) =
        fun ω => pick (aux ω) := by
      funext ω; dsimp only [ψ, aux, rest]
      congr 2; funext r
      exact Finset.sum_attach (Finset.univ.erase j0) (fun j => if h j ω = r then σ j ω * w j else 0)
    simpa [Function.comp_def, hEq] using hcomp
  have hpick_meas : Measurable (fun ω => pick (aux ω)) :=
    (Measurable.of_discrete (f := pick)).comp (hRestMeas.prodMk (hB.sign_rad j0).measurable)
  have hterm : ∀ r : Fin B,
      μ.real ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r}) =
        (1 / (B : ℝ)) * μ.real {ω | pick (aux ω) = r} := by
    intro r
    have heq : {ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r} =
        ((h j0) ⁻¹' {r}) ∩ ((fun ω => pick (aux ω)) ⁻¹' {r}) := rfl
    rw [heq, measureReal_def,
      hInd_pick.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton r) (MeasurableSet.singleton r),
      ENNReal.toReal_mul]
    change μ.real {ω | h j0 ω = r} * μ.real {ω | pick (aux ω) = r} = _
    rw [(hB.hash_unif j0).prob_eq r]
  have hpart : ∑ r : Fin B, μ.real {ω | pick (aux ω) = r} = 1 := by
    have hdisj : Pairwise (Function.onFun Disjoint fun r : Fin B => {ω | pick (aux ω) = r}) := by
      intro r₁ r₂ hne
      refine Set.disjoint_left.mpr fun ω h1 h2 => hne (h1.symm.trans h2)
    have huniv : (⋃ r : Fin B, {ω | pick (aux ω) = r}) = Set.univ := by
      ext ω; simp
    have hsum := measureReal_iUnion_fintype (μ := μ) hdisj
      (fun r => hpick_meas (MeasurableSet.singleton r))
    rw [huniv, probReal_univ] at hsum
    exact hsum.symm
  calc μ.real {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c}
      ≤ μ.real {ω | h j0 ω = pick (aux ω)} := hstep1
    _ ≤ ∑ r : Fin B, μ.real ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r}) := by
        rw [hunion]; exact measureReal_iUnion_fintype_le _
    _ = (1 / (B : ℝ)) * ∑ r : Fin B, μ.real {ω | pick (aux ω) = r} := by
        simp_rw [hterm, ← Finset.mul_sum]
    _ = 1 / (B : ℝ) := by rw [hpart, mul_one]

/-- **Sharp half-angle Spread per-block Fejér bound for `IsKNBlock`:**
uses `L · cos²(π L √B c / q)` instead of `2π L √B c / q`. -/
theorem knBlock_fejer_bound_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (w : Fin m → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hw_inf : ∀ j : Fin m, 2 * Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | knBlockModL2Norm h σ w q ω ≤ c} ≤
      (1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : Ω → ℤ := fun ω => ∑ j : Fin m, σ j ω * w j
  have hSmeas : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ => (hB.sign_rad j).measurable.mul_const (w j)
  have hsub : {ω | knBlockModL2Norm h σ w q ω ≤ c} ⊆
      {ω | |(centeredMod q (S ω) : ℝ)| ≤ Real.sqrt (B : ℝ) * c} := by
    intro ω hω
    have hrow : S ω = ∑ r : Fin B, knBlockCoord h σ w r ω := (knBlock_rowSum_eq h σ w ω).symm
    change |(centeredMod q (S ω) : ℝ)| ≤ Real.sqrt (B : ℝ) * c
    rw [hrow]
    exact (abs_centeredMod_sum_le_sqrt_mul_l2Norm hq (fun r => knBlockCoord h σ w r ω)).trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
  have hmarkov := measureReal_centeredMod_le_of_fejer_sharp (μ := μ) hSmeas.aemeasurable hL hq hsmall
  have hSigIndep : iIndepFun (fun j : Fin m => fun ω => (σ j ω : ℝ)) μ :=
    hB.sign_indep.comp (fun _ z => (z : ℝ)) (fun _ => Measurable.of_discrete)
  have hcos_bound : ∀ u ∈ Finset.Ico 1 L,
      ∫ ω, Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    intro u hu
    have huL : (u : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hu).2.le
    let X : Fin m → Ω → ℝ := fun j ω =>
      (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * (σ j ω : ℝ)
    have hXindep : iIndepFun X μ :=
      hSigIndep.comp (fun j (x : ℝ) => (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * x)
        (fun _ => measurable_const.mul measurable_id)
    have hXmeas : ∀ j, Measurable (X j) := fun j =>
      measurable_const.mul (Measurable.of_discrete.comp (hB.sign_rad j).measurable)
    have hXsin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0 := fun j => (hB.sign_rad j).integral_sin _
    have harg : ∀ ω, (u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) = ∑ j : Fin m, X j ω := by
      intro ω
      simp only [S, X, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod := (Analytic.integral_cos_sin_sum_of_iIndepFun hXindep
      (fun j => (hXmeas j).aemeasurable) hXsin Finset.univ).1
    have hrew : (fun ω => Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) =
        fun ω => Real.cos (∑ j : Fin m, X j ω) := funext fun ω => by rw [harg ω]
    rw [hrew, hprod]
    have hfac : ∀ j : Fin m, ∫ ω, Real.cos (X j ω) ∂μ =
        Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) :=
      fun j => (hB.sign_rad j).integral_cos _
    simp_rw [hfac]
    have hterm_le : ∀ j : Fin m,
        Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ≤
          Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) := by
      intro j
      have hθ : |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| ≤ Real.pi / 2 := by
        have h1 : |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| =
            2 * Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg u), abs_of_pos hqpos]
        rw [h1]
        have h2 : 2 * Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤
            2 * Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) := by gcongr
        exact h2.trans (hw_inf j)
      have hcos_le := Analytic.cos_le_exp_neg_sq_div_two hθ
      have hexp : -((2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2) =
          -(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2) := by ring
      rwa [hexp] at hcos_le
    have hcos_nn : ∀ j : Fin m, 0 ≤ Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) := by
      intro j
      have hθ : |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| ≤ Real.pi / 2 := by
        have h1 : |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| =
            2 * Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            abs_of_pos Real.pi_pos, abs_of_nonneg (Nat.cast_nonneg u), abs_of_pos hqpos]
        rw [h1]
        exact (show 2 * Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤
          2 * Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) by gcongr).trans (hw_inf j)
      exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
    calc ∏ j : Fin m, Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ))
        ≤ ∏ j : Fin m, Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) :=
          Finset.prod_le_prod (fun j _ => hcos_nn j) (fun j _ => hterm_le j)
      _ = Real.exp (∑ j : Fin m, -(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
          congr 1; simp only [sqNorm, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]
  have hfejer_int : ∫ ω, Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ ≤
      1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    have hrew : (fun ω => Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) =
        fun ω => 1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L,
          ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) :=
      funext fun ω => Analytic.fejerKernel_eq_cos_sum hL _
    rw [hrew]
    have hcos_int : ∀ u ∈ Finset.Ico 1 L,
        Integrable (fun ω => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) μ := fun u _ => by
      refine Integrable.mono' (integrable_const ((L - u : ℕ) : ℝ)) ?_ ?_
      · exact (Real.continuous_cos.measurable.comp
          ((((measurable_const.mul (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ)))).div_const _).const_mul _).comp hSmeas)).const_mul _ |>.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
    rw [integral_add (integrable_const 1) ((integrable_finsetSum _ hcos_int).const_mul _),
      integral_const, integral_const_mul, integral_finsetSum _ hcos_int]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hsum_le : (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L,
          ∫ ω, ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        2 * ∑ u ∈ Finset.Ico 1 L,
          Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [integral_const_mul]
      have hLu_le : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L u)
      have h1 := mul_le_mul_of_nonneg_left (hcos_bound u hu) (Nat.cast_nonneg (L - u))
      have h2 : ((L - u : ℕ) : ℝ) * Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
          (L : ℝ) * Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hLu_le (Real.exp_pos _).le
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 / (L : ℝ))
      have hcancel : (2 / (L : ℝ)) * ((L : ℝ) *
            Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) =
          2 * Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
        field_simp [hLpos.ne']
      rwa [hcancel] at h3
    linarith
  have hden_pos : 0 < (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ)) ^ 2 := by
    have harg_nn : 0 ≤ Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ) := by positivity
    have hcos_pos : 0 < Real.cos (Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsmall⟩
    positivity
  exact ((measureReal_mono hsub).trans hmarkov).trans (div_le_div_of_nonneg_right hfejer_int hden_pos.le)

/-! ### 3. Elementary schedule arithmetic & Theorem A.8 -/

private theorem kn_schedule_exp_bounds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let s : ℕ := max 2 (Int.toNat (Int.ceil (Real.log (1 / κ) / Real.log 2)))
    2 ≤ s ∧
    (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s + (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s ≤ κ ∧
    Real.exp (-(169 / 200 : ℝ) * (s : ℝ)) ≤ κ ∧
    64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) +
      (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s ≤ κ := by
  intro s
  have hs2 : 2 ≤ s := le_max_left _ _
  have hs2r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < 70 / 100 := by have := Real.log_two_lt_d9; linarith
  have hinv_gt1 : 1 < 1 / κ := (one_lt_div hκ0).mpr hκ1
  have hlog_pos : 0 < Real.log (1 / κ) := Real.log_pos hinv_gt1
  have hlog_le_s : Real.log (1 / κ) / Real.log 2 ≤ (s : ℝ) := by
    have h1 : Real.log (1 / κ) / Real.log 2 ≤ (Int.ceil (Real.log (1 / κ) / Real.log 2) : ℝ) :=
      Int.le_ceil _
    have hnn : 0 ≤ Int.ceil (Real.log (1 / κ) / Real.log 2) := Int.ceil_nonneg (by positivity)
    have h2 : (Int.ceil (Real.log (1 / κ) / Real.log 2) : ℝ) =
        ((Int.toNat (Int.ceil (Real.log (1 / κ) / Real.log 2)) : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    have h3 : ((Int.toNat (Int.ceil (Real.log (1 / κ) / Real.log 2)) : ℕ) : ℝ) ≤ (s : ℝ) := by
      exact_mod_cast le_max_right 2 _
    linarith
  have hs_log : Real.log (1 / κ) ≤ (s : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2_pos).mp hlog_le_s
  have hexp_le_κ : Real.exp (-(s : ℝ) * Real.log 2) ≤ κ := by
    have h1 : Real.exp (-Real.log (1 / κ)) = κ := by
      rw [Real.log_div one_ne_zero hκ0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hκ0]
    rw [← h1]
    exact Real.exp_le_exp.mpr (by linarith)
  have hhalf_pow : (1 / 2 : ℝ) ^ s = Real.exp (-(s : ℝ) * Real.log 2) := by
    rw [show -(s : ℝ) * Real.log 2 = (s : ℝ) * (-Real.log 2) by ring, Real.exp_nat_mul,
      Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  have hhalf_le_κ : (1 / 2 : ℝ) ^ s ≤ κ := hhalf_pow ▸ hexp_le_κ
  -- Upper base: `exp(-8) * (29/25)^32 ≤ 1 / 25`.
  have hbase_hi : Real.exp (-8) * (29 / 25 : ℝ) ^ 32 ≤ 1 / 25 := by
    have he8 : (2718 / 1000 : ℝ) ^ 8 < Real.exp 8 := by
      have h1 : (2718 / 1000 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 8 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; simpa using h2
    have hrat : (25 : ℝ) * (29 / 25 : ℝ) ^ 32 ≤ (2718 / 1000 : ℝ) ^ 8 := by norm_num
    have hprod : (25 : ℝ) * (29 / 25 : ℝ) ^ 32 < Real.exp 8 := lt_of_le_of_lt hrat he8
    rw [Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos 8)]
    linarith
  -- Lower base: `exp(5/2) * (269 / 10000) ≤ 1 / 3`.
  have hbase_lo : Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ) ≤ 1 / 3 := by
    have he5 : Real.exp 5 < 149 := by
      have h1 : Real.exp 1 < 2719 / 1000 := by have := Real.exp_one_lt_d9; linarith
      have h2 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at h2
      have h3 : (2719 / 1000 : ℝ) ^ 5 < 149 := by norm_num
      linarith
    have he52 : Real.exp (5 / 2 : ℝ) ≤ 1221 / 100 := by
      have hsq : Real.exp (5 / 2 : ℝ) ^ 2 = Real.exp 5 := by
        rw [sq, ← Real.exp_add]; congr 1; norm_num
      nlinarith [Real.exp_pos (5 / 2 : ℝ), hsq, he5]
    nlinarith [he52]
  have hpow_hi : (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s ≤ (1 / 144 : ℝ) * (1 / 2 : ℝ) ^ s := by
    calc (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s
        ≤ (1 / 25 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_hi s
      _ = (2 / 25 : ℝ) ^ s * (1 / 2 : ℝ) ^ s := by rw [← mul_pow]; ring_nf
      _ ≤ (2 / 25 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
      _ ≤ (1 / 144 : ℝ) * (1 / 2 : ℝ) ^ s := by
          refine mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hpow_lo : (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s ≤ (4 / 9 : ℝ) * (1 / 2 : ℝ) ^ s := by
    calc (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s
        ≤ (1 / 3 : ℝ) ^ s := pow_le_pow_left₀ (by positivity) hbase_lo s
      _ = (2 / 3 : ℝ) ^ s * (1 / 2 : ℝ) ^ s := by rw [← mul_pow]; ring_nf
      _ ≤ (2 / 3 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ s := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hs2
      _ = (4 / 9 : ℝ) * (1 / 2 : ℝ) ^ s := by norm_num
  have hwrap : 64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ s := by
    rw [hhalf_pow]
    have hs_exp : (s : ℝ) ≤ Real.exp ((s : ℝ) - 1) := by linarith [Real.add_one_le_exp ((s : ℝ) - 1)]
    have he6 : (387 : ℝ) ≤ Real.exp 6 := by
      have h1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h2 := pow_le_pow_left₀ (by norm_num) h1 6
      rw [← Real.exp_nat_mul] at h2
      have h3 : (387 : ℝ) ≤ (27 / 10 : ℝ) ^ 6 := by norm_num
      linarith
    have hexp_neg6 : Real.exp (-6 : ℝ) ≤ 1 / 387 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 6) (by norm_num)]
      linarith
    calc 64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ))
        ≤ 64 * Real.exp ((s : ℝ) - 1) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) := by
          gcongr
      _ = 64 * Real.exp (-(1 + (7 / 2 - Real.log 2) * (s : ℝ))) * Real.exp (-(s : ℝ) * Real.log 2) := by
          rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ 64 * Real.exp (-6 : ℝ) * Real.exp (-(s : ℝ) * Real.log 2) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)) (Real.exp_pos _).le
          nlinarith [hs2r, hlog2_lt]
      _ ≤ (1 / 2 : ℝ) * Real.exp (-(s : ℝ) * Real.log 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          linarith [hexp_neg6]
  refine ⟨hs2, ?_, ?_, ?_⟩
  · nlinarith [hpow_hi, hpow_lo, hhalf_le_κ, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s by positivity]
  · exact (Real.exp_le_exp.mpr (by nlinarith [hs2r, hlog2_lt])).trans hexp_le_κ
  · nlinarith [hwrap, hpow_lo, hhalf_le_κ, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s by positivity]

/-- Isolated Spread per-block Fejér bound (`≤ 1 / 4`) for `asymptotic_kn_32` (fast elaboration). -/
private theorem kn_spread_perBlock_le_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s m L q : ℕ} (hs2 : 2 ≤ s) (hL_pos : 0 < L) (hq : 0 < q)
    {h : Fin m → Ω → Fin 32} {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (w : Fin m → ℤ) {c : ℝ} (hc_pos : 0 < c)
    (hL_ge : 25 * Real.sqrt (s : ℝ) ≤ (L : ℝ))
    (h4Lc : 4 * (L : ℝ) * (Real.sqrt 32 * c) < (q : ℝ))
    (hpeaked : ∀ j : Fin m, |(w j : ℝ)| < (q : ℝ) / (4 * (L : ℝ)))
    (hspread : (q : ℝ) / (6 * Real.sqrt (s : ℝ)) ≤ l2Norm w) :
    μ.real {ω | knBlockModL2Norm h σ w q ω ≤ c} ≤ 1 / 4 := by
  have hsr_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrts_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsr_pos
  have hsqrt2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrts_ge2 : Real.sqrt 2 ≤ Real.sqrt (s : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hs2)
  have hw_inf : ∀ j : Fin m, 2 * Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
    intro j
    have h1 : |(w j : ℝ)| * (4 * (L : ℝ)) < (q : ℝ) := (lt_div_iff₀ (by positivity)).mp (hpeaked j)
    rw [div_le_iff₀ hqpos]; nlinarith [h1, Real.pi_pos]
  have hsmall : Real.pi * (L : ℝ) * (Real.sqrt 32 * c) / (q : ℝ) < Real.pi / 2 := by
    rw [div_lt_iff₀ hqpos]; nlinarith [h4Lc, Real.pi_pos]
  have hfejer := knBlock_fejer_bound_sharp hL_pos hq hB w hc_pos.le hw_inf hsmall
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * c) / (q : ℝ)) ^ 2 := by
    have harg_le : Real.pi * (L : ℝ) * (Real.sqrt 32 * c) / (q : ℝ) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ hqpos]; nlinarith [h4Lc, Real.pi_pos]
    have hcos1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) harg_le
    rw [Real.cos_pi_div_four] at hcos1
    have hsq := mul_self_le_mul_self (by positivity) hcos1
    rw [← sq, ← sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hsq_ge : (q : ℝ) ^ 2 / (36 * (s : ℝ)) ≤ sqNorm w := by
    have h2 := mul_self_le_mul_self (by positivity) hspread
    rw [← sq, ← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s), l2Norm_sq] at h2
    linarith
  have hsum_le : ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) * (3 * Real.sqrt 2 * Real.sqrt (s : ℝ) / Real.sqrt Real.pi) := by
    have ha_pos : 0 < Real.pi ^ 2 / (18 * (s : ℝ)) := by positivity
    have hmono : ∑ u ∈ Finset.Ico 1 L,
          Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
        ∑ u ∈ Finset.Ico 1 L, Real.exp (-(Real.pi ^ 2 / (18 * (s : ℝ)) * (u : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_
      have hstep : Real.pi ^ 2 / (18 * (s : ℝ)) * (u : ℝ) ^ 2 ≤
          2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hqpos)]
        have h1 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2)
        have h2 : 2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * ((q : ℝ) ^ 2 / (36 * (s : ℝ))) =
            Real.pi ^ 2 / (18 * (s : ℝ)) * (u : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
        linarith
      linarith
    have hg := fejer_gaussian_sum_le ha_pos L
    have hrad : Real.sqrt (Real.pi / (Real.pi ^ 2 / (18 * (s : ℝ)))) =
        3 * Real.sqrt 2 * Real.sqrt (s : ℝ) / Real.sqrt Real.pi := by
      have h1 : Real.pi / (Real.pi ^ 2 / (18 * (s : ℝ))) = 9 * 2 * (s : ℝ) / Real.pi := by
        field_simp [Real.pi_pos.ne', hsr_pos.ne']; ring
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        Real.sqrt_mul (by norm_num)]
      have h9 : Real.sqrt 9 = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h9]
    rw [hrad] at hg
    exact hmono.trans hg
  have hsqrt_pi : (177 / 100 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; nlinarith
  have hsqrt2_lt : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hnum_le : 1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
      (25 / 8 : ℝ) * Real.sqrt (s : ℝ) := by
    have hdiv1 : 3 * Real.sqrt 2 * Real.sqrt (s : ℝ) / Real.sqrt Real.pi <
        3 * (1415 / 1000 : ℝ) * Real.sqrt (s : ℝ) / (177 / 100 : ℝ) := by
      have hnum_lt : 3 * Real.sqrt 2 * Real.sqrt (s : ℝ) < 3 * (1415 / 1000 : ℝ) * Real.sqrt (s : ℝ) := by
        nlinarith [hsqrt2_lt, hsqrts_pos]
      exact (div_lt_div_of_pos_right hnum_lt (Real.sqrt_pos.mpr Real.pi_pos)).trans
        (div_lt_div_of_pos_left (by positivity) (by norm_num) hsqrt_pi)
    linarith [hsum_le, hdiv1, hsqrt2_gt, hsqrts_ge2]
  have hden_ge : (25 / 2 : ℝ) * Real.sqrt (s : ℝ) ≤
      (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * c) / (q : ℝ)) ^ 2 := by
    nlinarith [hL_ge, hcos_ge, hsqrts_pos]
  have hfin : (1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * c) / (q : ℝ)) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hnum_le, hden_ge]
  exact hfejer.trans hfin

/-- **Theorem A.8 (Asymptotic CLT-free scaling for block-sparse `KN(s, 32, M)`, 0 axioms).**
For every `κ ∈ (0, 1)`, `q > 0`, and dimension `m`, setting `s = max 2 ⌈log₂(1/κ)⌉` (`n = 32 s` rows),
`α = √(s / 2)`, `β = 2√s`, `b = 1350√s`, any `KN(s, 32, m)` projection achieves both two-sided integer
norm preservation and modular soundness up to error `κ`. -/
theorem asymptotic_kn_32 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let s : ℕ := max 2 (Int.toNat (Int.ceil (Real.log (1 / κ) / Real.log 2)))
    let α : ℝ := Real.sqrt ((s : ℝ) / 2)
    let β : ℝ := 2 * Real.sqrt (s : ℝ)
    let b : ℝ := 1350 * Real.sqrt (s : ℝ)
    ∀ (h : Fin s → Fin m → Ω → Fin 32) (σ : Fin s → Fin m → Ω → ℤ), IsKNMatrix h σ μ →
      (∀ w : Fin m → ℤ, w ≠ 0 →
        μ.real {ω | knMatrixL2Norm h σ w ω / l2Norm w ∉ Set.Icc α β} ≤ κ) ∧
      (∀ (w : Fin m → ℤ) (θ : ℝ), 0 < θ → θ ≤ (q : ℝ) / b →
        (∀ j : Fin m, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2)) → θ ≤ l2Norm w →
        μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ α * θ} ≤ κ) := by
  intro s α β b h σ hM
  have hsched := kn_schedule_exp_bounds hκ0 hκ1
  have hs2 : 2 ≤ s := hsched.1
  have hs_pos : 0 < s := by omega
  have hsr_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrts_pos : 0 < Real.sqrt (s : ℝ) := Real.sqrt_pos.mpr hsr_pos
  constructor
  · -- Part 1: Two-sided integer norm preservation.
    intro w hw
    have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr (sqNorm_pos hw)
    have hsub : {ω | knMatrixL2Norm h σ w ω / l2Norm w ∉ Set.Icc α β} ⊆
        {ω | knMatrixL2Norm h σ w ω ≤ α * l2Norm w} ∪
        {ω | β * l2Norm w < knMatrixL2Norm h σ w ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hω
      rcases hω with hlt | hgt
      · left; exact (div_le_iff₀ hnorm_pos).mp hlt.le
      · right; exact (lt_div_iff₀ hnorm_pos).mp hgt
    calc μ.real {ω | knMatrixL2Norm h σ w ω / l2Norm w ∉ Set.Icc α β}
        ≤ μ.real {ω | knMatrixL2Norm h σ w ω ≤ α * l2Norm w} +
          μ.real {ω | β * l2Norm w < knMatrixL2Norm h σ w ω} :=
            (measureReal_mono hsub).trans (measureReal_union_le _ _)
      _ ≤ (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s +
          (Real.exp (-8) * (29 / 25 : ℝ) ^ 32) ^ s :=
            add_le_add (kn_integer_lower_tail hM hw) (kn_integer_upper_tail hM hw)
      _ ≤ κ := by linarith [hsched.2.1]
  · -- Part 2: Three-regime modular soundness.
    intro w θ hθ hθq hw_bal hwθ
    have hw_ne : w ≠ 0 := by
      intro h0; have : l2Norm w = 0 := by rw [h0, l2Norm, sqNorm]; simp
      linarith
    let L : ℕ := Int.toNat (Int.ceil (25 * Real.sqrt (s : ℝ)))
    let c : ℝ := Real.sqrt 5 * θ
    let c_KN : ℝ := Real.sqrt 32 * c
    have hL_ge : 25 * Real.sqrt (s : ℝ) ≤ (L : ℝ) := by
      have h1 : 25 * Real.sqrt (s : ℝ) ≤ (Int.ceil (25 * Real.sqrt (s : ℝ)) : ℝ) := Int.le_ceil _
      have hnn : 0 ≤ Int.ceil (25 * Real.sqrt (s : ℝ)) := Int.ceil_nonneg (by positivity)
      have h2 : (Int.ceil (25 * Real.sqrt (s : ℝ)) : ℝ) = (L : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      linarith
    have hL_lt : (L : ℝ) < 25 * Real.sqrt (s : ℝ) + 1 := by
      have h1 := Int.ceil_lt_add_one (25 * Real.sqrt (s : ℝ))
      have hnn : 0 ≤ Int.ceil (25 * Real.sqrt (s : ℝ)) := Int.ceil_nonneg (by positivity)
      have h2 : (Int.ceil (25 * Real.sqrt (s : ℝ)) : ℝ) = (L : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      linarith
    have hL_pos : 0 < L := by
      have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
      exact_mod_cast this
    have hc_pos : 0 < c := by positivity
    have hsqrt2_gt : (141 / 100 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hsqrts_ge2 : Real.sqrt 2 ≤ Real.sqrt (s : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hs2)
    have h4LcKN_lt_q : 4 * (L : ℝ) * c_KN < (q : ℝ) := by
      have hL_le : (L : ℝ) < 2571 / 100 * Real.sqrt (s : ℝ) := by linarith
      have hcKN_eq : c_KN = Real.sqrt 160 * θ := by
        dsimp only [c_KN, c]
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
        norm_num
      have hsqrt160_lt : Real.sqrt 160 < 1265 / 100 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hcKN_lt : c_KN < 1265 / 100 * θ := by rw [hcKN_eq]; nlinarith [hsqrt160_lt, hθ]
      have hθ_le : θ * (1350 * Real.sqrt (s : ℝ)) ≤ (q : ℝ) := by
        rwa [le_div_iff₀ (by positivity)] at hθq
      nlinarith [hL_le, hcKN_lt, hθ_le, hθ, hsqrts_pos, hL_ge]
    -- Unified Markov + Hoeffding lift from per-block `≤ 1 / 4` to global `≤ κ`:
    have hmarkov_lift :
        (∀ blk : Fin s, μ.real {ω | knBlockModL2Norm (h blk) (σ blk) w q ω ≤ c} ≤ 1 / 4) →
        μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ α * θ} ≤ κ := by
      intro hper
      let T : Fin s → Set (Fin 32 → ℤ) := fun _ => {v | l2Norm (fun r => centeredMod q (v r)) ≤ c}
      have hsub : {ω | knMatrixModL2Norm h σ w q ω ≤ α * θ} ⊆
          {ω | (1 / 4 + 13 / 20 : ℝ) * (s : ℝ) ≤
            ∑ blk : Fin s, if knBlockVec (h blk) (σ blk) w ω ∈ T blk then (1 : ℝ) else 0} := by
        intro ω hω
        have hsq : ∑ blk : Fin s, (knBlockModL2Norm (h blk) (σ blk) w q ω) ^ 2 ≤
            (1 / 10 : ℝ) * (s : ℝ) * c ^ 2 := by
          have h1 : (knMatrixModL2Norm h σ w q ω) ^ 2 ≤ (α * θ) ^ 2 := by
            have hnn : 0 ≤ knMatrixModL2Norm h σ w q ω := Real.sqrt_nonneg _
            have hω' : knMatrixModL2Norm h σ w q ω ≤ α * θ := hω
            nlinarith [hnn, hω']
          have h2 : (knMatrixModL2Norm h σ w q ω) ^ 2 =
              ∑ blk : Fin s, (knBlockModL2Norm (h blk) (σ blk) w q ω) ^ 2 := by
            unfold knMatrixModL2Norm
            exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have h3 : (α * θ) ^ 2 = (1 / 10 : ℝ) * (s : ℝ) * c ^ 2 := by
            dsimp only [α, c]
            rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (s : ℝ) / 2),
              mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
            ring
          linarith
        have hcnt := markov_count_le (f := fun blk => knBlockModL2Norm (h blk) (σ blk) w q ω)
          (fun _ => l2Norm_nonneg _) hc_pos hsq
        have heq_const : (1 / 4 + 13 / 20 : ℝ) = 9 / 10 := by norm_num
        rw [heq_const]; exact hcnt
      have hZmeas : ∀ blk : Fin s, AEMeasurable (knBlockVec (h blk) (σ blk) w) μ := fun blk => by
        unfold knBlockVec
        refine (measurable_pi_lambda _ fun r => Finset.measurable_sum _ fun j _ => ?_).aemeasurable
        exact (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then p.2 * w j else 0)).comp
          (((hM.block blk).hash_unif j).measurable.prodMk ((hM.block blk).sign_rad j).measurable)
      have hhoeff := hoeffding_bernoulli_sum_ge (hM.iIndepFun_blockVec w) hZmeas (T := T)
        (fun _ => MeasurableSet.of_discrete) (p := 1 / 4) (t := 13 / 20) (by norm_num) hper
      have hexp_eq : -(2 * (13 / 20 : ℝ) ^ 2 * (s : ℝ)) = -(169 / 200 : ℝ) * (s : ℝ) := by ring
      rw [hexp_eq] at hhoeff
      exact (measureReal_mono hsub).trans (hhoeff.trans hsched.2.2.1)
    -- Exhaustive 3-regime split on `w`:
    by_cases hpeaked : ∃ j0 : Fin m, (q : ℝ) / (4 * (L : ℝ)) ≤ |(w j0 : ℝ)|
    · -- Regime 1 (Peaked)
      obtain ⟨j0, hj0⟩ := hpeaked
      refine hmarkov_lift fun blk => ?_
      have hw_le : |(w j0 : ℝ)| ≤ (q : ℝ) / 2 :=
        abs_le.mpr ⟨by linarith [(hw_bal j0).1], (hw_bal j0).2⟩
      have hw_gt : 2 * c < |(w j0 : ℝ)| := by
        have hsqrt32_gt2 : (2 : ℝ) < Real.sqrt 32 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        have hL_pos_r : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
        have h8Lc : 8 * (L : ℝ) * c < (q : ℝ) := by
          have hmul : 0 < 4 * (L : ℝ) * c := by positivity
          have : 8 * (L : ℝ) * c < 4 * (L : ℝ) * c_KN := by
            dsimp only [c_KN]; nlinarith [hsqrt32_gt2, hmul]
          linarith
        have h1 : 2 * c < (q : ℝ) / (4 * (L : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        linarith
      exact (knBlock_peaked_perBlock_le hq (hM.block blk) w j0 hw_le hw_gt).trans (by norm_num)
    · push Not at hpeaked
      by_cases hspread : (q : ℝ) / (6 * Real.sqrt (s : ℝ)) ≤ l2Norm w
      · -- Regime 2 (Spread)
        refine hmarkov_lift fun blk =>
          kn_spread_perBlock_le_quarter hs2 hL_pos hq (hM.block blk) w hc_pos hL_ge h4LcKN_lt_q hpeaked hspread
      · -- Regime 3 (Short: `‖w‖₂ < q / (6√s)`)
        push Not at hspread
        let E_wrap : Set Ω := {ω | ∃ (blk : Fin s) (r : Fin 32),
          (q : ℝ) / 2 ≤ |(knBlockCoord (h blk) (σ blk) w r ω : ℝ)|}
        let E_lo : Set Ω := {ω | knMatrixL2Norm h σ w ω ≤ α * l2Norm w}
        have hcov : {ω | knMatrixModL2Norm h σ w q ω ≤ α * θ} ⊆ E_lo ∪ E_wrap := by
          intro ω hω
          by_cases hwrap : ω ∈ E_wrap
          · exact Or.inr hwrap
          · left
            simp only [E_wrap, Set.mem_setOf_eq, not_exists, not_le] at hwrap
            have heq : knMatrixModL2Norm h σ w q ω = knMatrixL2Norm h σ w ω := by
              unfold knMatrixModL2Norm knMatrixL2Norm
              congr 1; refine Finset.sum_congr rfl fun blk _ => ?_
              unfold knBlockModL2Norm knBlockEnergy
              rw [l2Norm_sq]; unfold sqNorm
              refine Finset.sum_congr rfl fun r _ => ?_
              dsimp only
              rw [centeredMod_eq_self_of_abs_lt hq (hwrap blk r), ← knBlockCoordR_intCast]
            change knMatrixL2Norm h σ w ω ≤ α * l2Norm w
            rw [← heq]
            exact hω.trans (mul_le_mul_of_nonneg_left hwθ (by positivity))
        have hsq_pos : 0 < sqNorm w := sqNorm_pos hw_ne
        have hsq_lt : sqNorm w < (q : ℝ) ^ 2 / (36 * (s : ℝ)) := by
          have h1 := mul_self_lt_mul_self (l2Norm_nonneg w) hspread
          rw [← sq, l2Norm_sq, ← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg s)] at h1
          linarith
        have hwrap_prob : μ.real E_wrap ≤ 64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) := by
          have hraw := hM.prob_exists_coord_ge_le w (ε := (q : ℝ) / 2) (by positivity)
          have hcoeff : 2 * ((s : ℝ) * (32 : ℝ)) = 64 * (s : ℝ) := by ring
          have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) ≤
              Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h1 : (9 / 2 : ℝ) * (s : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) := by
              rw [le_div_iff₀ (by positivity)]
              have h2 : 36 * (s : ℝ) * sqNorm w < (q : ℝ) ^ 2 := by
                rwa [lt_div_iff₀ (by positivity), mul_comm] at hsq_lt
              linarith
            have hrew : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) =
                -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by ring
            rw [hrew]; linarith
          calc μ.real E_wrap
              ≤ 2 * ((s : ℝ) * (32 : ℝ)) * Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := hraw
            _ = 64 * (s : ℝ) * Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by rw [hcoeff]
            _ ≤ 64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) :=
                mul_le_mul_of_nonneg_left hexp_le (by positivity)
        calc μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ α * θ}
            ≤ μ.real E_lo + μ.real E_wrap := (measureReal_mono hcov).trans (measureReal_union_le _ _)
          _ ≤ (Real.exp (5 / 2 : ℝ) * (269 / 10000 : ℝ)) ^ s +
              64 * (s : ℝ) * Real.exp (-(9 / 2 : ℝ) * (s : ℝ)) :=
                add_le_add (kn_integer_lower_tail hM hw_ne) hwrap_prob
          _ ≤ κ := by linarith [hsched.2.2.2]

end Talon.AsymptoticKN
