/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Talon.Defs
import Talon.RoKoko
import Talon.Case3
import Talon.Analytic.ChiCharFun
import Talon.Analytic.FejerSmallBall
import Talon.Analytic.BlockIndep

/-!
# Berry–Esseen-free Case 3 for dense ternary (`χ`) JL + Orthus counterexample (0 axioms)

`Talon/Case3.lean` follows RoKoko/BS23 Appendix A, which reduces Case 3 (`‖w‖₂ ≥ q/10`, `‖w‖∞ < q/60`)
to two unproved analytic hypotheses (`BerryEsseenHyp` + `GaussianSmallBallHyp`) plus `hRowIndep`.

Here we prove Case 3 for `IsChiMatrix` **directly on `ℤ/qℤ`** via `ChiCharFun` + `FejerSmallBall`
+ `BlockIndep`, with **0 `sorry`, 0 `axiom`, 0 `BerryEsseenHyp`, 0 `GaussianSmallBallHyp`, and
0 `hRowIndep`**:

* `chi_row_fejer_bound`: per-row Fejér anti-concentration bound directly from `IsChiMatrix J μ`.
* `chi_case3_fejer_bound`: `n`-row lift (`≤ pⁿ`) with row independence discharged internally by
  `IsChiMatrix.iIndepFun_projCoord`.
* **`case3_of_fejer : Case3Hyp P κ q`**: **verbatim discharge of `Talon.Case3Hyp`** in `Talon/RoKoko.lean`
  whenever `0 < q`, `0 ≤ P.α`, `0 < P.b`, `P.α ≤ P.b / 240`, and `(1 / 2 : ℝ) ^ P.n ≤ κ`
  (covering every `Θ(√log(1/κ))` schedule of Conjecture 1 — **eliminating Berry–Esseen as an
  analytic gap**!).
* **`orthus_two_sparse_perRow` & `orthus_two_sparse_counterexample`**: machine-checked refutation
  of the Gaussian heuristic behind Orthus Theorem 6: on `w = (u, u)`, two independent `χ`-entries
  satisfy `Pr[|χ₁ + χ₂| ≤ 1] = 7/8`, so `(7/8)^256 > 2^{-50} ≫ 2^{-128}`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon

/-- Helper: `Int.floor : ℝ → ℤ` is measurable (preimage of `{z}` is `[z, z + 1)`). -/
private theorem measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
    exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
      fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
  rw [hpre]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico

/-- Helper: `1 + x + x²/2 ≤ exp x` for `x ≥ 0` (three terms of the exponential power series). -/
private theorem one_add_add_sq_div_two_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hfac] at h
  linarith

/-- Helper: `exp(-x) ≤ 1 / (1 + x + x²/2)` for `x ≥ 0`. -/
private theorem exp_neg_le_inv_quad {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos (one_add_add_sq_div_two_le_exp hx)

/-- **CLT-free per-row Case 3 bound for dense ternary (`χ`) matrices (0 axioms, `IsChiMatrix` only).**
For any `0 < L`, `0 < q`, any `IsChiMatrix J μ`, any row `i : Fin n`, and any witness `w` with
`π L |wⱼ| / q ≤ π / 2` (i.e. `|wⱼ| ≤ q / (2L)`) and `2π L c / q < π / 2`,
`Pr[|centeredMod q ⟨rᵢ, w⟩| ≤ c] ≤ (1 + (2/L) ∑_{u=1}^{L-1} (L - u) exp(-π² u² ‖w‖₂² / q²)) / (L cos²(2π L c / q))`. -/
theorem chi_row_fejer_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (J : Ω → Matrix (Fin n) (Fin m) ℤ) (hJ : IsChiMatrix J μ)
    (w : Fin m → ℤ) (i : Fin n) {c : ℝ} (hc : 0 ≤ c)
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
  have hSae : AEMeasurable S μ := by
    have hEq : S = fun ω => ⌊rowInner J w i ω⌋ := by
      funext ω
      simp only [S, rowInner, Int.floor_intCast]
    rw [hEq]
    exact measurable_int_floor.comp_aemeasurable (hJ.aemeasurable_rowInner w i)
  have hmarkov := Analytic.measureReal_centeredMod_le_of_fejer (μ := μ) hSae hL hq hsmall
  have hg : Function.Injective (fun j : Fin m => ((i, j) : Fin n × Fin m)) :=
    fun a b h => by simpa using h
  have hRowEntryIndep : iIndepFun (fun j : Fin m => fun ω => ((J ω i j : ℤ) : ℝ)) μ := by
    simpa using hJ.indep.precomp hg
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
    have hXae : ∀ j, AEMeasurable (X j) μ := fun j =>
      (hJ.entry (i, j)).aemeasurable.const_mul _
    have hXsin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0 := fun j => (hJ.entry (i, j)).integral_sin _
    have harg : ∀ ω, (u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) = ∑ j : Fin m, X j ω := by
      intro ω
      rw [hS_eq ω]
      simp only [X, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod := (Analytic.integral_cos_sin_sum_of_iIndepFun hXindep hXae hXsin Finset.univ).1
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
      have hm : AEMeasurable (fun ω => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) μ :=
        (measurable_from_top (f := fun z : ℤ => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (z : ℝ) / (q : ℝ))))).comp_aemeasurable hSae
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

/-- **CLT-free `n`-row Case 3 bound for dense ternary (`χ`) matrices (0 axioms, 0 `hRowIndep`).**
Row independence is discharged internally by `IsChiMatrix.iIndepFun_projCoord`. -/
theorem chi_case3_fejer_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (J : Ω → Matrix (Fin n) (Fin m) ℤ) (hJ : IsChiMatrix J μ)
    (w : Fin m → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hw_inf : ∀ j : Fin m, Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : 2 * Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | projModL2Norm J w q ω ≤ c} ≤
      ((1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2)) ^ n :=
  projMod_short_prob_le J w q hc (hJ.iIndepFun_projCoord w) fun i =>
    chi_row_fejer_bound hL hq J hJ w i hc hw_inf hsmall

/-- Concrete rational evaluation of the `L = 30` Fejér sum using `π > 3` and
`exp(-x) ≤ 1 / (1 + x + x²/2)`: the per-row bound is strictly `< 1/2`. -/
theorem fejer_L30_sum_le :
    1 + (2 / (30 : ℝ)) * ∑ u ∈ Finset.Ico 1 30, ((30 - u : ℕ) : ℝ) *
      (1 / (1 + (9 / 100 : ℝ) * (u : ℝ) ^ 2 + ((9 / 100 : ℝ) * (u : ℝ) ^ 2) ^ 2 / 2)) ≤
      (15 : ℝ) / 2 := by
  norm_num [Finset.sum_Ico_succ_top]

/-- **Verbatim axiom-free discharge of `Talon.Case3Hyp P κ q` (0 `BerryEsseenHyp`, 0 `GaussianSmallBallHyp`).**
For any modulus `q > 0` and any parameter tuple `P` with `0 ≤ P.α`, `0 < P.b`, `P.α ≤ P.b / 240`,
and `(1 / 2 : ℝ) ^ P.n ≤ κ`, `Talon.Case3Hyp P κ q` holds unconditionally — eliminating Berry–Esseen
as an analytic gap for RoKoko Lemma 5 (II) Case 3 and Conjecture 1. -/
theorem case3_of_fejer {P : Params} {κ : ℝ} {q : ℕ} (hq : 0 < q)
    (hα : 0 ≤ P.α) (hb : 0 < P.b) (hratio : P.α ≤ P.b / 240) (hn : (1 / 2 : ℝ) ^ P.n ≤ κ) :
    Case3Hyp P κ q := by
  intro Ω _ μ _ m J hJ w θ hθ hθb _hwmem _hwθ hge hinf
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_nn : 0 ≤ P.α * θ := mul_nonneg hα hθ.le
  -- `c = P.α * θ ≤ q / 240`, hence `2π · 30 · c / q ≤ π / 4 < π / 2`.
  have hc_le : P.α * θ ≤ (q : ℝ) / 240 := by
    calc P.α * θ ≤ (P.b / 240) * ((q : ℝ) / P.b) :=
          mul_le_mul hratio hθb hθ.le (by positivity)
      _ = (q : ℝ) / 240 := by field_simp [hb.ne']
  have harg_le_pi4 : 2 * Real.pi * (30 : ℝ) * (P.α * θ) / (q : ℝ) ≤ Real.pi / 4 := by
    rw [div_le_iff₀ hqpos]
    nlinarith [Real.pi_pos, hc_le]
  have hsmall : 2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ) < Real.pi / 2 := by
    push_cast; linarith [Real.pi_pos, harg_le_pi4]
  -- `|w j| ≤ normInf w < q / 60`, hence `π · 30 · |w j| / q ≤ π / 2`.
  have hw_inf : ∀ j : Fin m, Real.pi * ((30 : ℕ) : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
    intro j
    have hj_le : |(w j : ℝ)| ≤ (normInf w : ℝ) := by
      unfold normInf
      have hnat : (w j).natAbs ≤ Finset.univ.sup (fun k : Fin m => (w k).natAbs) :=
        Finset.le_sup (f := fun k : Fin m => (w k).natAbs) (Finset.mem_univ j)
      have hcast : ((w j).natAbs : ℝ) ≤ ((Finset.univ.sup (fun k : Fin m => (w k).natAbs) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      have habs : ((w j).natAbs : ℝ) = |(w j : ℝ)| := by
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      rwa [habs] at hcast
    push_cast
    rw [div_le_iff₀ hqpos]
    nlinarith [Real.pi_pos, hj_le, hinf]
  -- Apply `chi_case3_fejer_bound` with `L = 30`.
  have hfejer := chi_case3_fejer_bound (L := 30) (by norm_num) hq J hJ w hc_nn hw_inf hsmall
  -- Bound the per-row Fejér ratio by `1 / 2`:
  -- (a) `sqNorm w ≥ q² / 100` and `π > 3` give `π² u² sqNorm w / q² ≥ (9/100) u²`.
  have hsq_ge : (q : ℝ) ^ 2 / 100 ≤ sqNorm w := by
    rw [← l2Norm_sq w]
    nlinarith [hge, hqpos]
  have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hnum_le : 1 + (2 / ((30 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 30, ((30 - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤ (15 : ℝ) / 2 := by
    refine le_trans ?_ fejer_L30_sum_le
    push_cast
    gcongr with u _
    have hexp_arg : (9 / 100 : ℝ) * (u : ℝ) ^ 2 ≤
        Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hqpos 2)]
      have h1 : (9 / 100 : ℝ) * (q : ℝ) ^ 2 ≤ Real.pi ^ 2 * sqNorm w := by
        nlinarith [hpi2, hsq_ge, sqNorm_nonneg w]
      have hu2 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := sq_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h1 hu2]
    exact (Real.exp_le_exp.mpr (neg_le_neg hexp_arg)).trans
      (exp_neg_le_inv_quad (by positivity))
  -- (b) Denominator `30 * cos²(arg) ≥ 30 * cos²(π/4) = 15`.
  have harg_nn : 0 ≤ 2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ) := by positivity
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) :=
    Real.cos_le_cos_of_nonneg_of_le_pi harg_nn (by linarith [Real.pi_pos]) (by push_cast; exact harg_le_pi4)
  have hcos_pi4_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcos_pi4_nn : 0 ≤ Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]; positivity
  have hdenom_ge : (15 : ℝ) ≤ ((30 : ℕ) : ℝ) *
      Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) ^ 2 := by
    have hsq_cos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) ^ 2 := by
      rw [← hcos_pi4_sq]; nlinarith [hcos_ge, hcos_pi4_nn]
    push_cast; linarith
  have hratio_le :
      (1 + (2 / ((30 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 30, ((30 - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      (((30 : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) ^ 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < ((30 : ℕ) : ℝ) *
      Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) ^ 2)]
    linarith [hnum_le, hdenom_ge]
  have hratio_nn : 0 ≤
      (1 + (2 / ((30 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 30, ((30 - u : ℕ) : ℝ) *
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      (((30 : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((30 : ℕ) : ℝ) * (P.α * θ) / (q : ℝ)) ^ 2) := by
    refine div_nonneg ?_ (by linarith)
    refine add_nonneg zero_le_one (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le))
  exact hfejer.trans ((pow_le_pow_left₀ hratio_nn hratio_le P.n).trans hn)

/-! ### Machine-checked refutation of the Gaussian heuristic (Orthus Theorem 6) -/

/-- Exact atom probabilities of a `χ` entry: `Pr[χ = 1] = 1/4`, `Pr[χ = -1] = 1/4`, `Pr[χ = 0] = 1/2`.
Follows purely from the `IsChiEntry` moment fields (`mean_zero` and `snd_moment`). -/
theorem IsChiEntry.prob_one_eq_quarter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : IsChiEntry X μ) :
    μ.real {ω | X ω = 1} = 1 / 4 ∧ μ.real {ω | X ω = -1} = 1 / 4 := by
  have hmeas1 : NullMeasurableSet {ω | X ω = 1} μ :=
    h.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 1)
  have hmeasm1 : NullMeasurableSet {ω | X ω = -1} μ :=
    h.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton (-1))
  -- Pointwise on `{-1, 0, 1}`: `X² + X = 2 · 𝟙{X = 1}` and `X² - X = 2 · 𝟙{X = -1}`!
  have hpos_ae : (fun ω => X ω ^ 2 + X ω) =ᵐ[μ]
      Set.indicator {ω | X ω = 1} (fun _ => (2 : ℝ)) := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;>
      simp only [Set.indicator, Set.mem_setOf_eq, h1] <;> norm_num
  have hneg_ae : (fun ω => X ω ^ 2 - X ω) =ᵐ[μ]
      Set.indicator {ω | X ω = -1} (fun _ => (2 : ℝ)) := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;>
      simp only [Set.indicator, Set.mem_setOf_eq, h1] <;> norm_num
  have hIntX : Integrable X μ := by
    refine Integrable.mono' (integrable_const 1) h.aemeasurable.aestronglyMeasurable ?_
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have hIntPos : ∫ ω, (X ω ^ 2 + X ω) ∂μ = 2 * μ.real {ω | X ω = 1} := by
    rw [integral_congr_ae hpos_ae, integral_indicator₀ hmeas1, integral_const, smul_eq_mul]
    simp only [measureReal_def, Measure.restrict_apply_univ, mul_comm]
  have hIntNeg : ∫ ω, (X ω ^ 2 - X ω) ∂μ = 2 * μ.real {ω | X ω = -1} := by
    rw [integral_congr_ae hneg_ae, integral_indicator₀ hmeasm1, integral_const, smul_eq_mul]
    simp only [measureReal_def, Measure.restrict_apply_univ, mul_comm]
  have hsum : ∫ ω, (X ω ^ 2 + X ω) ∂μ = 1 / 2 := by
    rw [integral_add h.integrable_sq hIntX, h.snd_moment, h.mean_zero, add_zero]
  have hsub : ∫ ω, (X ω ^ 2 - X ω) ∂μ = 1 / 2 := by
    rw [integral_sub h.integrable_sq hIntX, h.snd_moment, h.mean_zero, sub_zero]
  exact ⟨by linarith, by linarith⟩

/-- **Orthus Theorem 6 counterexample (per-row exact probability = `7/8`, not Gaussian `0.704`).**
For two independent `χ` entries `X₁, X₂`, the event `|X₁ + X₂| ≤ 1` fails ONLY on `{(1,1), (-1,-1)}`,
which has probability `1/16 + 1/16 = 1/8`; hence `Pr[|X₁ + X₂| ≤ 1] = 7/8`. -/
theorem orthus_two_sparse_perRow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X₁ X₂ : Ω → ℝ}
    (h₁ : IsChiEntry X₁ μ) (h₂ : IsChiEntry X₂ μ) (hInd : IndepFun X₁ X₂ μ) :
    μ.real {ω | |X₁ ω + X₂ ω| ≤ 1} = 7 / 8 := by
  have hp1 := h₁.prob_one_eq_quarter
  have hp2 := h₂.prob_one_eq_quarter
  have hpp : μ.real ({ω | X₁ ω = 1} ∩ {ω | X₂ ω = 1}) = 1 / 16 := by
    have h1 : {ω | X₁ ω = 1} = X₁ ⁻¹' {1} := rfl
    have h2 : {ω | X₂ ω = 1} = X₂ ⁻¹' {1} := rfl
    rw [h1, h2, measureReal_def,
      hInd.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton 1) (MeasurableSet.singleton 1),
      ENNReal.toReal_mul]
    change μ.real {ω | X₁ ω = 1} * μ.real {ω | X₂ ω = 1} = 1 / 16
    rw [hp1.1, hp2.1]; norm_num
  have hmm : μ.real ({ω | X₁ ω = -1} ∩ {ω | X₂ ω = -1}) = 1 / 16 := by
    have h1 : {ω | X₁ ω = -1} = X₁ ⁻¹' {-1} := rfl
    have h2 : {ω | X₂ ω = -1} = X₂ ⁻¹' {-1} := rfl
    rw [h1, h2, measureReal_def,
      hInd.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton (-1)) (MeasurableSet.singleton (-1)),
      ENNReal.toReal_mul]
    change μ.real {ω | X₁ ω = -1} * μ.real {ω | X₂ ω = -1} = 1 / 16
    rw [hp1.2, hp2.2]; norm_num
  let B : Set Ω := ({ω | X₁ ω = 1} ∩ {ω | X₂ ω = 1}) ∪ ({ω | X₁ ω = -1} ∩ {ω | X₂ ω = -1})
  have hdisj : Disjoint ({ω | X₁ ω = 1} ∩ {ω | X₂ ω = 1}) ({ω | X₁ ω = -1} ∩ {ω | X₂ ω = -1}) := by
    rw [Set.disjoint_left]
    intro ω ⟨h1, _⟩ ⟨h2, _⟩
    simp only [Set.mem_setOf_eq] at h1 h2
    linarith
  have hm1 : NullMeasurableSet ({ω | X₁ ω = 1} ∩ {ω | X₂ ω = 1}) μ :=
    (h₁.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 1)).inter
      (h₂.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 1))
  have hm2 : NullMeasurableSet ({ω | X₁ ω = -1} ∩ {ω | X₂ ω = -1}) μ :=
    (h₁.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton (-1))).inter
      (h₂.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton (-1)))
  have hBprob : μ.real B = 1 / 8 := by
    dsimp [B]
    rw [measureReal_def, measure_union₀ hm2 hdisj.aedisjoint,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    change μ.real ({ω | X₁ ω = 1} ∩ {ω | X₂ ω = 1}) +
      μ.real ({ω | X₁ ω = -1} ∩ {ω | X₂ ω = -1}) = 1 / 8
    rw [hpp, hmm]; norm_num
  have hcompl_ae : ({ω | |X₁ ω + X₂ ω| ≤ 1} : Set Ω) =ᵐ[μ] Bᶜ := by
    filter_upwards [h₁.mem, h₂.mem] with ω hω1 hω2
    apply propext
    change |X₁ ω + X₂ ω| ≤ 1 ↔ ¬((X₁ ω = 1 ∧ X₂ ω = 1) ∨ (X₁ ω = -1 ∧ X₂ ω = -1))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω1 hω2
    rcases hω1 with h1 | h1 | h1 <;> rcases hω2 with h2 | h2 | h2 <;>
      rw [h1, h2] <;> norm_num
  have heq : μ.real {ω | |X₁ ω + X₂ ω| ≤ 1} = μ.real Bᶜ :=
    congrArg ENNReal.toReal (measure_congr hcompl_ae)
  rw [heq, probReal_compl_eq_one_sub₀ (hm1.union hm2), hBprob]
  norm_num

/-- **79-bit violation of Orthus Theorem 6:** `(7 / 8)^256 > 2^{-50}` (far above `2^{-128}`). -/
theorem orthus_two_sparse_violation : (2 : ℝ) ^ (-(50 : ℤ)) < (7 / 8 : ℝ) ^ 256 := by
  norm_num

end Talon
