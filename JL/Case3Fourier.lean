/-
Copyright (c) 2026. Released under Apache 2.0 license.
JL-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import JL.Defs
import JL.Case3
import JL.Analytic.ChiCharFun
import JL.Analytic.FejerSmallBall

/-!
# Berry–Esseen-free Case 3 for dense ternary (`χ`) JL via the Fejér kernel (0 axioms)

`JL/Case3.lean` follows RoKoko/BS23 Appendix A, which reduces Case 3 (`‖w‖₂ ≥ q/10`, `‖w‖∞ < q/60`)
to two unproved analytic hypotheses: `BerryEsseenHyp` and `GaussianSmallBallHyp`.

Here we prove Case 3 per-row and `n`-row anti-concentration for `IsChiMatrix` **directly on `ℤ/qℤ`**
using `JL.Analytic.ChiCharFun` (`E[cos(t·χ)] = cos²(t/2) ≥ 0`) and `JL.Analytic.FejerSmallBall`,
with **0 `sorry`, 0 `axiom`, 0 `BerryEsseenHyp`, 0 `GaussianSmallBallHyp`, and no wrap-around split
or sub-vector `v`-construction**:

* `chi_row_fejer_bound`: for any `0 < L`, `0 < q`, any row `i` of a `χ`-matrix `J`, and any witness
  `w` with `|wⱼ| ≤ q / (2L)` and `2π L c / q < π / 2`,
  `Pr[|centeredMod q ⟨rᵢ, w⟩| ≤ c] ≤ (1 + (2/L) ∑_{u=1}^{L-1} (L - u) exp(-π² u² ‖w‖₂² / q²)) / (L cos²(2π L c / q))`.
* `chi_case3_fejer_bound`: lifts the per-row bound to `{‖Jw mod q‖₂ ≤ c}` via `projMod_short_prob_le`
  (`≤ pⁿ`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace JL

/-- **CLT-free per-row Case 3 bound for dense ternary (`χ`) matrices (0 axioms).**
Replaces `BerryEsseenHyp` + `GaussianSmallBallHyp` + the wrap-around split in `JL/Case3.lean`:
for any `0 < L`, `0 < q`, and witness `w` with `π L |wⱼ| / q ≤ π / 2` (i.e. `|wⱼ| ≤ q / (2L)`)
and `2π L c / q < π / 2`,
`Pr[|centeredMod q ⟨rᵢ, w⟩| ≤ c] ≤ (1 + (2/L) ∑_{u=1}^{L-1} (L - u) exp(-π² u² ‖w‖₂² / q²)) / (L cos²(2π L c / q))`. -/
theorem chi_row_fejer_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (J : Ω → Matrix (Fin n) (Fin m) ℤ) (hJ : IsChiMatrix J μ)
    (w : Fin m → ℤ) (i : Fin n)
    (hJmeas : ∀ j : Fin m, Measurable (fun ω => J ω i j))
    {c : ℝ} (hc : 0 ≤ c)
    (hw_inf : ∀ j : Fin m, Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : 2 * Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ c} ≤
      (1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : Ω → ℤ := fun ω => (proj J w) ω i
  have hS_eq : ∀ ω, S ω = ∑ j : Fin m, J ω i j * w j := fun ω => by
    simp only [S, proj, Matrix.mulVec, dotProduct]
  have hSmeas : Measurable S := by
    have hfun : S = fun ω => ∑ j : Fin m, J ω i j * w j := funext hS_eq
    rw [hfun]
    exact Finset.measurable_sum Finset.univ fun j _ => (hJmeas j).mul_const (w j)
  have hmarkov := Analytic.measureReal_centeredMod_le_of_fejer (μ := μ) hSmeas.aemeasurable hL hq hsmall
  -- Row-`i` entries are jointly independent.
  have hg : Function.Injective (fun j : Fin m => ((i, j) : Fin n × Fin m)) :=
    fun a b h => by simpa using h
  have hRowEntryIndep : iIndepFun (fun j : Fin m => fun ω => ((J ω i j : ℤ) : ℝ)) μ := by
    simpa using hJ.indep.precomp hg
  -- Bound each Fourier mode `u ∈ Ico 1 L`: `E[cos(2π u S / q)] = ∏ cos²(π u wⱼ / q) ≤ exp(-π² u² ‖w‖₂² / q²)`.
  have hcos_bound : ∀ u ∈ Finset.Ico 1 L,
      ∫ ω, Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    intro u hu
    have huL : (u : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hu).2.le
    let X : Fin m → Ω → ℝ := fun j ω =>
      (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * ((J ω i j : ℤ) : ℝ)
    have hXindep : iIndepFun X μ :=
      hRowEntryIndep.comp (fun j (x : ℝ) => (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * x)
        (fun j => measurable_const.mul measurable_id)
    have hXmeas : ∀ j, Measurable (X j) := fun j =>
      measurable_const.mul (measurable_from_top.comp (hJmeas j))
    have hXsin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0 := fun j => (hJ.entry (i, j)).integral_sin _
    have harg : ∀ ω, (u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) = ∑ j : Fin m, X j ω := by
      intro ω
      rw [hS_eq ω]
      simp only [X, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod := (Analytic.integral_cos_sin_sum_of_iIndepFun hXindep hXmeas hXsin Finset.univ).1
    have hrew : (fun ω => Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) =
        fun ω => Real.cos (∑ j : Fin m, X j ω) := funext fun ω => by rw [harg ω]
    rw [hrew, hprod]
    have hfac : ∀ j : Fin m, ∫ ω, Real.cos (X j ω) ∂μ =
        Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 := by
      intro j
      rw [(hJ.entry (i, j)).integral_cos_eq_sq]
      congr 2; ring
    simp_rw [hfac]
    have hθ_le : ∀ j : Fin m, |Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| ≤ Real.pi / 2 := by
      intro j
      have h1 : |Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| =
          Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) := by
        rw [abs_div, abs_mul, abs_mul,
          abs_of_nonneg Real.pi_pos.le,
          abs_of_nonneg (Nat.cast_nonneg u),
          abs_of_nonneg hqpos.le]
      rw [h1]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huL Real.pi_pos.le) (abs_nonneg _)) hqpos.le).trans (hw_inf j)
    calc ∏ j : Fin m, Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2
        ≤ ∏ j : Fin m, Real.exp (-((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2)) := by
          refine Finset.prod_le_prod (fun j _ => sq_nonneg _) fun j _ => ?_
          have hcos := Analytic.cos_le_exp_neg_sq_div_two (hθ_le j)
          have hcos_nn : 0 ≤ Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) :=
            Real.cos_nonneg_of_mem_Icc (abs_le.mp (hθ_le j))
          calc Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2
              ≤ Real.exp (-((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2)) ^ 2 :=
                sq_le_sq' (by linarith [Real.exp_pos (-((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2))]) hcos
            _ = Real.exp (-((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (∑ j : Fin m, -((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
          congr 1
          unfold sqNorm
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Integrate `fejerKernel_eq_cos_sum` term by term.
  have hint_fejer : ∫ ω, Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ ≤
      1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    have hrew : (fun ω => Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) =
        fun ω => 1 + (2 / (L : ℝ)) *
          ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
            Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) :=
      funext fun ω => Analytic.fejerKernel_eq_cos_sum hL _
    have hterm_int : ∀ u ∈ Finset.Ico 1 L,
        Integrable (fun ω => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) μ := by
      intro u _
      have hm : Measurable (fun ω => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) :=
        (measurable_from_top (f := fun z : ℤ => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (z : ℝ) / (q : ℝ))))).comp hSmeas
      refine Integrable.mono' (integrable_const ((L - u : ℕ) : ℝ)) hm.aestronglyMeasurable ?_
      filter_upwards with ω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
    rw [hrew, integral_add (integrable_const 1)
      ((integrable_finsetSum _ hterm_int).const_mul _),
      integral_const, integral_const_mul, integral_finsetSum _ hterm_int]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hsum_le : ∑ u ∈ Finset.Ico 1 L,
          ∫ ω, ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcos_bound u hu) (Nat.cast_nonneg _)
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLpos.le, hsum_le]
  have harg_nn : 0 ≤ 2 * Real.pi * (L : ℝ) * c / (q : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, harg_nn], hsmall⟩
  exact hmarkov.trans (div_le_div_of_nonneg_right hint_fejer (by positivity))

/-- **CLT-free `n`-row Case 3 bound for dense ternary (`χ`) matrices (0 axioms).**
Lifts `chi_row_fejer_bound` across `n` independent rows via `projMod_short_prob_le`, giving
`Pr[‖Jw mod q‖₂ ≤ c] ≤ pⁿ` with NO `BerryEsseenHyp` and NO `GaussianSmallBallHyp`. -/
theorem chi_case3_fejer_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (J : Ω → Matrix (Fin n) (Fin m) ℤ) (hJ : IsChiMatrix J μ)
    (hJmeas : ∀ (i : Fin n) (j : Fin m), Measurable (fun ω => J ω i j))
    (w : Fin m → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hRowIndep : iIndepFun (fun i : Fin n => projCoord J w i) μ)
    (hw_inf : ∀ j : Fin m, Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : 2 * Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | projModL2Norm J w q ω ≤ c} ≤
      ((1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2)) ^ n :=
  projMod_short_prob_le J w q hc hRowIndep fun i =>
    chi_row_fejer_bound hL hq J hJ w i (hJmeas i) hc hw_inf hsmall

end JL
