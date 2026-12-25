/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Moments.SubGaussian
import Talon.Defs
import Talon.RoKoko
import Talon.Case3Fourier
import Talon.KaneNelson
import Talon.KaneNelsonUpperTail
import Talon.DenseImpossibility

/-!
# Asymptotic CLT-free scaling for dense `Bin₁` JL — Resolution of RoKoko Conjecture 1 (0 axioms)

Machine-checked proof of **Theorem A.7** (resolving RoKoko [KLNOT26, Conjecture 1] unconditionally
for every `κ ∈ (0, 1)` and every modulus `q > 0`, with **0 axioms** and **0 `sorry`**):

* Shared toolkit (reused by `Talon/AsymptoticKN.lean` and `Talon/ComposedKNModular.lean`):
  - `abs_centeredMod_eq_of_abs_le_half_q`: `|centeredMod q z| = |z|` for all `|z| ≤ q / 2` (even `q` included).
  - `exp_neg_le_quad`: `exp(-u) ≤ 1 - u + u² / 2` for `u ≥ 0`.
  - `markov_count_le`: Markov row/block localization (`∑ fᵢ² ≤ 0.1 n c² ⟹ |{i | fᵢ ≤ c}| ≥ 0.9 n`).
  - `hoeffding_bernoulli_sum_ge`: Hoeffding concentration for sums of independent Bernoulli indicators.
  - `fejerKernel_ge_of_abs_le_sharp` & `measureReal_centeredMod_le_of_fejer_sharp`: sharp half-angle
    Fejér lower bound `L · cos²(π L c / q) ≤ fejerKernel L (2π x / q)`.
  - `fejer_gaussian_sum_le`: integral comparison `∑_{u=1}^{L-1} exp(-a u²) ≤ (1/2) √(π / a)`.
* `asymptotic_dense_jl`: for every `κ ∈ (0, 1)`, `q > 0`, `n = max 8 ⌈8 log₂(1/κ)⌉`,
  `α = √n / 4`, `β = 2√n`, `b = 64√n`:
  1. Two-sided integer norm preservation: `Pr[‖Jw‖₂ / ‖w‖₂ ∉ [α, β]] ≤ κ`.
  2. Modular soundness: for `0 < θ ≤ q / b`, `w ∈ [-q/2, q/2]^m`, `θ ≤ ‖w‖₂`:
     `Pr[‖Jw mod q‖₂ ≤ α θ] ≤ κ`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.Asymptotic

/-! ### 1. Shared analytic, modular, Fejér, and concentration toolkit -/

/-- Exact modular identity up to the even-`q` endpoint: if `0 < q` and `|(z : ℝ)| ≤ q / 2`, then
`|(centeredMod q z : ℝ)| = |(z : ℝ)|`. -/
theorem abs_centeredMod_eq_of_abs_le_half_q {q : ℕ} (hq : 0 < q) {z : ℤ}
    (hz : |(z : ℝ)| ≤ (q : ℝ) / 2) :
    |(centeredMod q z : ℝ)| = |(z : ℝ)| := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · rw [KaneNelson.centeredMod_eq_self_of_abs_lt hq hlt]
  · -- Endpoint `|z| = q / 2`, so `q = 2 * |z|` is even and `centeredMod q z = -|z|`.
    have h2 : 2 * |(z : ℝ)| = (q : ℝ) := by linarith
    have h2z : (2 : ℤ) * |z| = (q : ℤ) := by exact_mod_cast h2
    have habs_nat : (z.natAbs : ℤ) = |z| := Int.natCast_natAbs z
    have hq_even : q = 2 * z.natAbs := by omega
    have hbmod : centeredMod q z = -(z.natAbs : ℤ) := by
      unfold centeredMod Int.bmod
      rcases Int.natAbs_eq z with hz_pos | hz_neg
      · have hmod : z % (q : ℤ) = (z.natAbs : ℤ) := by
          rw [hz_pos, hq_even]
          exact Int.emod_eq_of_lt (by omega) (by omega)
        rw [hmod]
        dsimp only
        rw [if_neg (by omega)]
        omega
      · have hmod : z % (q : ℤ) = (z.natAbs : ℤ) := by
          rw [hz_neg, hq_even]
          have h1 : (-(z.natAbs : ℤ)) % ((2 * z.natAbs : ℕ) : ℤ) =
              (-(z.natAbs : ℤ) + ((2 * z.natAbs : ℕ) : ℤ)) % ((2 * z.natAbs : ℕ) : ℤ) := by
            rw [Int.add_emod_right]
          rw [h1]
          have h2' : -(z.natAbs : ℤ) + ((2 * z.natAbs : ℕ) : ℤ) = (z.natAbs : ℤ) := by omega
          rw [h2']
          have hlt : (z.natAbs : ℤ) < ((2 * z.natAbs : ℕ) : ℤ) := by omega
          simpa [Int.natAbs_neg, Int.natAbs_natCast] using Int.emod_eq_of_lt (Nat.cast_nonneg _) hlt
        rw [hmod]
        dsimp only
        rw [if_neg (by omega)]
        omega
    rw [hbmod]
    simp only [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
    have hcast : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hcast

/-- Elementary quadratic upper bound for `exp(-u)` on `[0, ∞)`: `exp(-u) ≤ 1 - u + u² / 2`. -/
theorem exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let f : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (-1 + t + Real.exp (-t)) t := by
    intro t _
    have ha : HasDerivAt (fun s : ℝ => (1 : ℝ) - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      have h := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      have hval : ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 = t := by norm_num
      rwa [hval] at h
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := ha.add hb
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    have hsub := h1.sub h2
    have hval : -1 + t - -Real.exp (-t) = -1 + t + Real.exp (-t) := by ring
    rwa [hval] at hsub
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (Continuous.continuousOn (by fun_prop))
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have hf0 : f 0 = 0 := by simp [f]
  have hge : f 0 ≤ f u := hmono Set.self_mem_Ici hu hu
  dsimp only [f] at hge hf0
  linarith

/-- **Markov localization on a finite sum of squares.**
If `f : Fin n → ℝ` is nonnegative and `∑ i, f i ^ 2 ≤ (1/10) * n * c²` (`c > 0`), then at least
`0.9 * n` coordinates satisfy `f i ≤ c`. -/
theorem markov_count_le {n : ℕ} {f : Fin n → ℝ} (_hf : ∀ i, 0 ≤ f i) {c : ℝ} (hc : 0 < c)
    (hsum : ∑ i : Fin n, f i ^ 2 ≤ (1 / 10 : ℝ) * (n : ℝ) * c ^ 2) :
    (9 / 10 : ℝ) * (n : ℝ) ≤ ∑ i : Fin n, if f i ≤ c then (1 : ℝ) else 0 := by
  classical
  let bad : Finset (Fin n) := Finset.univ.filter (fun i => c < f i)
  let good : Finset (Fin n) := Finset.univ.filter (fun i => f i ≤ c)
  have hbad_sq : (bad.card : ℝ) * c ^ 2 ≤ ∑ i ∈ bad, f i ^ 2 := by
    calc (bad.card : ℝ) * c ^ 2
        = ∑ _i ∈ bad, c ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ bad, f i ^ 2 := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hlt : c < f i := (Finset.mem_filter.mp hi).2
          nlinarith [hc, hlt]
  have hbad_le : (bad.card : ℝ) * c ^ 2 ≤ (1 / 10 : ℝ) * (n : ℝ) * c ^ 2 :=
    hbad_sq.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun i _ _ => sq_nonneg (f i)).trans hsum)
  have hbad_card : (bad.card : ℝ) ≤ (1 / 10 : ℝ) * (n : ℝ) := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    nlinarith [hbad_le, hc2]
  have hcompl : bad.card + good.card = n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i => c < f i)
    have hneg : Finset.univ.filter (fun i : Fin n => ¬(c < f i)) = good := by
      ext i; simp [good, not_lt]
    rw [hneg, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hgood_sum : (∑ i : Fin n, if f i ≤ c then (1 : ℝ) else 0) = (good.card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hgood_sum]
  have hcompl_r : (bad.card : ℝ) + (good.card : ℝ) = (n : ℝ) := by exact_mod_cast hcompl
  linarith

open Classical in
/-- **Hoeffding inequality for sums of independent Bernoulli indicators (0 axioms).**
If `Z : Fin n → Ω → γ` are mutually independent and `Pr[Z i ∈ T i] ≤ p` for every `i`, then for
any `t ≥ 0`: `Pr[(p + t) * n ≤ ∑ i, 𝟙{Z i ∈ T i}] ≤ exp(-2 * t² * n)`. -/
theorem hoeffding_bernoulli_sum_ge {Ω γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {Z : Fin n → Ω → γ} (hInd : iIndepFun Z μ) (hZmeas : ∀ i, AEMeasurable (Z i) μ)
    {T : Fin n → Set γ} (hTmeas : ∀ i, MeasurableSet (T i))
    {p t : ℝ} (ht : 0 ≤ t)
    (hper : ∀ i : Fin n, μ.real {ω | Z i ω ∈ T i} ≤ p) :
    μ.real {ω | (p + t) * (n : ℝ) ≤ ∑ i : Fin n, if Z i ω ∈ T i then (1 : ℝ) else 0} ≤
      Real.exp (-(2 * t ^ 2 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let p_i : Fin n → ℝ := fun i => μ.real {ω | Z i ω ∈ T i}
  let g : Fin n → γ → ℝ := fun i x => (if x ∈ T i then (1 : ℝ) else 0) - p_i i
  have hg_meas : ∀ i, Measurable (g i) := fun i =>
    (Measurable.ite (hTmeas i) measurable_const measurable_const).sub measurable_const
  let Y : Fin n → Ω → ℝ := fun i ω => g i (Z i ω)
  have hY_ind : iIndepFun Y μ := hInd.comp g hg_meas
  have hY_sg : ∀ i ∈ (Finset.univ : Finset (Fin n)), HasSubgaussianMGF (Y i) (1 / 4 : NNReal) μ := by
    intro i _
    have hae : AEMeasurable (Y i) μ := (hg_meas i).comp_aemeasurable (hZmeas i)
    have hpi_nn : 0 ≤ p_i i := measureReal_nonneg
    have hpi_le1 : p_i i ≤ 1 := measureReal_le_one
    have hmem : ∀ᵐ ω ∂μ, Y i ω ∈ Set.Icc (-p_i i) (1 - p_i i) := by
      refine Filter.Eventually.of_forall fun ω => ?_
      dsimp only [Y, g]
      split_ifs <;> constructor <;> linarith
    have hmean : ∫ ω, Y i ω ∂μ = 0 := by
      have hB_eq : (fun ω => if Z i ω ∈ T i then (1 : ℝ) else 0) =
          (Z i ⁻¹' T i).indicator (fun _ => (1 : ℝ)) := by
        funext ω; simp [Set.indicator]
      have hB_int : Integrable (fun ω => if Z i ω ∈ T i then (1 : ℝ) else 0) μ := by
        rw [hB_eq]
        exact (integrable_const 1).indicator₀ ((hZmeas i).nullMeasurableSet_preimage (hTmeas i))
      have hY_eq : Y i = fun ω => (if Z i ω ∈ T i then (1 : ℝ) else 0) - p_i i := rfl
      rw [hY_eq, integral_sub hB_int (integrable_const _), hB_eq,
        integral_indicator₀ ((hZmeas i).nullMeasurableSet_preimage (hTmeas i)),
        integral_const, integral_const]
      simp only [smul_eq_mul, mul_one, one_mul, measureReal_def,
        Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one, p_i]
      exact sub_self _
    have hraw := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hae hmem hmean
    have hparam : (‖(1 - p_i i) - (-p_i i)‖₊ / 2) ^ 2 = (1 / 4 : NNReal) := by
      apply NNReal.coe_injective
      push_cast
      have hdiff : (1 - p_i i) - (-p_i i) = (1 : ℝ) := by ring
      rw [hdiff, norm_one]
      norm_num
    rwa [hparam] at hraw
  have hsum_sg := HasSubgaussianMGF.sum_of_iIndepFun hY_ind hY_sg
  have htail := hsum_sg.measure_ge_le (ε := t * (n : ℝ)) (by positivity)
  have hsub : {ω | (p + t) * (n : ℝ) ≤ ∑ i : Fin n, if Z i ω ∈ T i then (1 : ℝ) else 0} ⊆
      {ω | t * (n : ℝ) ≤ ∑ i : Fin n, Y i ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hY_sum : ∑ i : Fin n, Y i ω =
        (∑ i : Fin n, if Z i ω ∈ T i then (1 : ℝ) else 0) - ∑ i : Fin n, p_i i := by
      simp [Y, g, Finset.sum_sub_distrib]
    have hp_sum : ∑ i : Fin n, p_i i ≤ p * (n : ℝ) := by
      calc ∑ i : Fin n, p_i i
          ≤ ∑ _i : Fin n, p := Finset.sum_le_sum fun i _ => hper i
        _ = p * (n : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    linarith
  have hsum_c : ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : NNReal) : NNReal) : ℝ) =
      (n : ℝ) / 4 := by
    push_cast; simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hexp_eq : -(t * (n : ℝ)) ^ 2 /
      (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : NNReal) : NNReal) : ℝ)) =
      -(2 * t ^ 2 * (n : ℝ)) := by
    rw [hsum_c]
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    field_simp [hn_pos.ne']; ring
  calc μ.real {ω | (p + t) * (n : ℝ) ≤ ∑ i : Fin n, if Z i ω ∈ T i then (1 : ℝ) else 0}
      ≤ μ.real {ω | t * (n : ℝ) ≤ ∑ i : Fin n, Y i ω} := measureReal_mono hsub
    _ ≤ Real.exp (-(t * (n : ℝ)) ^ 2 /
          (2 * ((∑ _i ∈ (Finset.univ : Finset (Fin n)), (1 / 4 : NNReal) : NNReal) : ℝ))) := htail
    _ = Real.exp (-(2 * t ^ 2 * (n : ℝ))) := by rw [hexp_eq]

/-- **Sharp half-angle Fejér lower bound:** if `|θ| ≤ δ` and `L · δ / 2 ≤ π / 2`, then
`L · cos²(L · δ / 2) ≤ fejerKernel L θ`. Proved cleanly by rotating the exponential sum by
`-(L - 1) θ / 2` (zero `0/0` Dirichlet singularity!). -/
theorem fejerKernel_ge_of_abs_le_sharp {L : ℕ} (hL : 0 < L) {θ δ : ℝ}
    (hθ : |θ| ≤ δ) (hδL : (L : ℝ) * δ / 2 ≤ Real.pi / 2) :
    (L : ℝ) * Real.cos ((L : ℝ) * δ / 2) ^ 2 ≤ Analytic.fejerKernel L θ := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hδ0 : 0 ≤ δ := (abs_nonneg θ).trans hθ
  set α : ℝ := ((L : ℝ) - 1) * θ / 2
  -- Rotation identity: `(∑ cos(tθ))² + (∑ sin(tθ))² = (∑ cos(tθ - α))² + (∑ sin(tθ - α))²`.
  let C : ℝ := ∑ t ∈ range L, Real.cos ((t : ℝ) * θ)
  let S : ℝ := ∑ t ∈ range L, Real.sin ((t : ℝ) * θ)
  let C' : ℝ := ∑ t ∈ range L, Real.cos ((t : ℝ) * θ - α)
  let S' : ℝ := ∑ t ∈ range L, Real.sin ((t : ℝ) * θ - α)
  have hC' : C' = C * Real.cos α + S * Real.sin α := by
    simp only [C', C, S, Real.cos_sub, Finset.sum_add_distrib, Finset.sum_mul]
  have hS' : S' = S * Real.cos α - C * Real.sin α := by
    simp only [S', C, S, Real.sin_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  have hrot : C' ^ 2 + S' ^ 2 = C ^ 2 + S ^ 2 := by
    rw [hC', hS']
    have hcs := Real.sin_sq_add_cos_sq α
    nlinarith [sq_nonneg (Real.cos α), sq_nonneg (Real.sin α)]
  have hcos_nn : 0 ≤ Real.cos ((L : ℝ) * δ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [mul_nonneg hLpos.le hδ0, Real.pi_pos], hδL⟩
  have hC'_ge : (L : ℝ) * Real.cos ((L : ℝ) * δ / 2) ≤ C' := by
    calc (L : ℝ) * Real.cos ((L : ℝ) * δ / 2)
        = ∑ _t ∈ range L, Real.cos ((L : ℝ) * δ / 2) := by simp
      _ ≤ ∑ t ∈ range L, Real.cos ((t : ℝ) * θ - α) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have htL : t + 1 ≤ L := Finset.mem_range.mp ht
          have ht_le : (t : ℝ) ≤ (L : ℝ) - 1 := by
            have : (t : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast htL
            linarith
          have habs_coeff : |(t : ℝ) - ((L : ℝ) - 1) / 2| ≤ (L : ℝ) / 2 := by
            rw [abs_le]
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t]
          have habs : |(t : ℝ) * θ - α| ≤ (L : ℝ) * δ / 2 := by
            have hfac : (t : ℝ) * θ - α = ((t : ℝ) - ((L : ℝ) - 1) / 2) * θ := by dsimp [α]; ring
            rw [hfac, abs_mul]
            have h1 := mul_le_mul habs_coeff hθ (abs_nonneg θ) (by positivity)
            linarith
          rw [← Real.cos_abs ((t : ℝ) * θ - α)]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
            (hδL.trans (by linarith [Real.pi_pos])) habs
  have hsq : ((L : ℝ) * Real.cos ((L : ℝ) * δ / 2)) ^ 2 ≤ C' ^ 2 := by
    nlinarith [mul_nonneg hLpos.le hcos_nn, hC'_ge]
  unfold Analytic.fejerKernel
  rw [le_div_iff₀ hLpos]
  change (L : ℝ) * Real.cos ((L : ℝ) * δ / 2) ^ 2 * (L : ℝ) ≤ C ^ 2 + S ^ 2
  nlinarith [hrot, hsq, sq_nonneg S']

/-- Sharp modular Fejér Markov small-ball bound on `ℤ/qℤ` using half-angle `π L c / q`. -/
theorem measureReal_centeredMod_le_of_fejer_sharp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {S : Ω → ℤ} (hS : AEMeasurable S μ) {L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    {c : ℝ} (hsmall : Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} ≤
      (∫ ω, Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ) /
        ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  by_cases hc : c < 0
  · have hempty : {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact hc.trans_le (abs_nonneg _)
    rw [hempty, measureReal_empty]
    exact div_nonneg (integral_nonneg fun ω => Analytic.fejerKernel_nonneg L _) (by positivity)
  push Not at hc
  have harg0 : 0 ≤ Real.pi * (L : ℝ) * c / (q : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsmall⟩
  set M : ℝ := (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2
  have hMpos : 0 < M := by positivity
  set f : Ω → ℝ := fun ω => Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))
  have hf_meas : AEMeasurable f μ := by
    have hcont : Continuous fun θ : ℝ => Analytic.fejerKernel L θ := by
      unfold Analytic.fejerKernel; fun_prop
    exact hcont.measurable.comp_aemeasurable
      (((measurable_const.mul (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ)))).div_const _).comp_aemeasurable hS)
  have hf_int : Integrable f μ := by
    refine Integrable.mono' (integrable_const (2 * (L : ℝ))) hf_meas.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Analytic.fejerKernel_nonneg L _)]
    exact Analytic.fejerKernel_le L hL _
  have hsub : {ω | |(centeredMod q (S ω) : ℝ)| ≤ c} ⊆ {ω | M ≤ f ω} := by
    intro ω hω
    change M ≤ Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))
    rw [Analytic.fejerKernel_centeredMod L q hq (S ω)]
    have hθ : |2 * Real.pi * (centeredMod q (S ω) : ℝ) / (q : ℝ)| ≤ 2 * Real.pi * c / (q : ℝ) := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        abs_of_nonneg hqpos.le]
      gcongr; exact hω
    have hmul : (L : ℝ) * (2 * Real.pi * c / (q : ℝ)) / 2 = Real.pi * (L : ℝ) * c / (q : ℝ) := by ring
    have hstep := fejerKernel_ge_of_abs_le_sharp hL hθ (by rw [hmul]; exact hsmall.le)
    simpa [M, hmul] using hstep
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall fun ω =>
    Analytic.fejerKernel_nonneg L _) hf_int M
  rw [le_div_iff₀' hMpos]
  calc M * μ.real {ω | |(centeredMod q (S ω) : ℝ)| ≤ c}
      ≤ M * μ.real {ω | M ≤ f ω} := mul_le_mul_of_nonneg_left (measureReal_mono hsub) hMpos.le
    _ ≤ ∫ ω, f ω ∂μ := hmarkov

/-- **Integral comparison for Gaussian sums:** for any `a > 0` and any `L : ℕ`,
`∑ u ∈ Ico 1 L, exp(-a * u²) ≤ (1/2) * √(π / a)`. -/
theorem fejer_gaussian_sum_le {a : ℝ} (ha : 0 < a) (L : ℕ) :
    ∑ u ∈ Finset.Ico 1 L, Real.exp (-(a * (u : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) * Real.sqrt (Real.pi / a) := by
  rcases le_or_gt L 1 with hL1 | hL1
  · have hemp : Finset.Ico 1 L = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]; positivity
  have hstep : ∀ u : ℕ, 1 ≤ u →
      Real.exp (-(a * (u : ℝ) ^ 2)) ≤
        ∫ x in ((u : ℝ) - 1)..(u : ℝ), Real.exp (-(a * x ^ 2)) := by
    intro u hu
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hcont : Continuous (fun x : ℝ => Real.exp (-(a * x ^ 2))) := by fun_prop
    have hle : ∀ x ∈ Set.Icc ((u : ℝ) - 1) (u : ℝ),
        Real.exp (-(a * (u : ℝ) ^ 2)) ≤ Real.exp (-(a * x ^ 2)) := by
      intro x hx
      apply Real.exp_le_exp.mpr
      have hx0 : 0 ≤ x := by linarith [hx.1, hu1]
      have hsq : x ^ 2 ≤ (u : ℝ) ^ 2 := by nlinarith [hx.2, hx0]
      nlinarith [ha, hsq]
    calc Real.exp (-(a * (u : ℝ) ^ 2))
        = ∫ _x in ((u : ℝ) - 1)..(u : ℝ), Real.exp (-(a * (u : ℝ) ^ 2)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ x in ((u : ℝ) - 1)..(u : ℝ), Real.exp (-(a * x ^ 2)) :=
            intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
              (hcont.intervalIntegrable _ _) hle
  have htele : ∀ k : ℕ, 1 ≤ k →
      ∑ u ∈ Finset.Ico 1 k, ∫ x in ((u : ℝ) - 1)..(u : ℝ), Real.exp (-(a * x ^ 2)) =
        ∫ x in (0 : ℝ)..((k : ℝ) - 1), Real.exp (-(a * x ^ 2)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, ih]
      have hcont : Continuous (fun x : ℝ => Real.exp (-(a * x ^ 2))) := by fun_prop
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (0 : ℝ) ((m : ℝ) - 1))
        (hcont.intervalIntegrable (μ := volume) ((m : ℝ) - 1) (m : ℝ))
      have hcast : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hcast]
      exact hadd
  have hsum_le_int : ∑ u ∈ Finset.Ico 1 L, Real.exp (-(a * (u : ℝ) ^ 2)) ≤
      ∫ x in (0 : ℝ)..((L : ℝ) - 1), Real.exp (-(a * x ^ 2)) := by
    rw [← htele L (by omega)]
    exact Finset.sum_le_sum fun u hu => hstep u (Finset.mem_Ico.mp hu).1
  have hL0 : (0 : ℝ) ≤ (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have hint_eq : ∫ x in (0 : ℝ)..((L : ℝ) - 1), Real.exp (-(a * x ^ 2)) =
      ∫ x in Set.Ioc (0 : ℝ) ((L : ℝ) - 1), Real.exp (-(a * x ^ 2)) :=
    intervalIntegral.integral_of_le hL0
  have hint_g : Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2))) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha
  have hIoc_le : ∫ x in Set.Ioc (0 : ℝ) ((L : ℝ) - 1), Real.exp (-(a * x ^ 2)) ≤
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2)) :=
    setIntegral_mono_set hint_g.integrableOn
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ hx => hx.1)
  have hhalf : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2)) =
      (1 / 2 : ℝ) * Real.sqrt (Real.pi / a) := by
    have hfull : ∫ x : ℝ, Real.exp (-(a * x ^ 2)) = Real.sqrt (Real.pi / a) := by
      simpa [neg_mul] using integral_gaussian a
    have hsplit : (∫ x in Set.Iic (0 : ℝ), Real.exp (-(a * x ^ 2))) +
        (∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2))) = ∫ x : ℝ, Real.exp (-(a * x ^ 2)) := by
      rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_g.integrableOn hint_g.integrableOn, Set.Iic_union_Ioi, Measure.restrict_univ]
    have hsym : ∫ x in Set.Iic (0 : ℝ), Real.exp (-(a * x ^ 2)) =
        ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(a * x ^ 2)) := by
      have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := fun x : ℝ => Real.exp (-(a * x ^ 2)))
      simp only [neg_zero, neg_sq] at hneg
      exact hneg.symm
    rw [hsym, hfull] at hsplit
    linarith
  linarith [hsum_le_int, hint_eq, hIoc_le, hhalf]

/-! ### 2. Two-sided integer norm preservation for `IsChiMatrix` -/

/-- **Upper exponential MGF of a unit-normalized `χ` row:** `∫ exp(X² / 4) dμ ≤ √2`.
Directly derived from `n0_rowSubgaussian` + Hubbard--Stratonovich (`stdGauss`). -/
theorem chi_row_exp_sq_div_four_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) (i : Fin n) :
    Integrable (fun ω => Real.exp ((rowInner J w i ω / l2Norm w) ^ 2 / 4)) μ ∧
    ∫ ω, Real.exp ((rowInner J w i ω / l2Norm w) ^ 2 / 4) ∂μ ≤ Real.sqrt 2 := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let X : Ω → ℝ := fun ω => rowInner J w i ω / l2Norm w
  have hX_sg : HasSubgaussianMGF X (1 : NNReal) μ := by
    have hraw := n0_rowSubgaussian μ J hJ w i
    have hmul := hraw.const_mul (l2Norm w)⁻¹
    have hfun : (fun ω => (l2Norm w)⁻¹ * rowInner J w i ω) = X := by
      funext ω; dsimp [X]; ring
    rw [hfun] at hmul
    convert hmul using 1
    apply NNReal.coe_injective
    push_cast
    rw [Real.coe_toNNReal _ (sqNorm_nonneg w)]
    change (1 : ℝ) = (l2Norm w)⁻¹ ^ 2 * sqNorm w
    rw [inv_pow, l2Norm_sq, inv_mul_cancel₀ hsq_pos.ne']
  have hX_meas : AEMeasurable X μ :=
    (hJ.aemeasurable_rowInner w i).div_const _
  -- Hubbard–Stratonovich via Tonelli on `μ × stdGauss`:
  -- `exp(X² / 4) = ∫ g, exp((g / √2) * X) ∂stdGauss`.
  have hhs : ∀ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) =
      ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * X ω)) ∂KaneNelson.stdGauss := by
    intro ω
    have hint := KaneNelson.integrable_exp_mul_stdGauss (X ω / Real.sqrt 2)
    have hrew : (fun g : ℝ => Real.exp ((g / Real.sqrt 2) * X ω)) =
        fun g : ℝ => Real.exp ((X ω / Real.sqrt 2) * g) := by
      funext g; congr 1; ring
    have heq : ∫ g : ℝ, Real.exp ((X ω / Real.sqrt 2) * g) ∂KaneNelson.stdGauss =
        Real.exp (X ω ^ 2 / 4) := by
      rw [KaneNelson.integral_exp_mul_stdGauss]
      congr 1
      rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    rw [← heq, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    congr 1; ext g; congr 2; ring
  -- Measure-theoretic measurability of `(ω, g) ↦ ofReal (exp ((g / √2) * X ω))` using AE representative:
  let Xm : Ω → ℝ := hX_meas.mk X
  have hXm_meas : Measurable Xm := hX_meas.measurable_mk
  have hXm_ae : X =ᵐ[μ] Xm := hX_meas.ae_eq_mk
  have hlint : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ ≤ ENNReal.ofReal (Real.sqrt 2) := by
    have hcongr1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω ^ 2 / 4)) ∂μ =
        ∫⁻ ω, ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * Xm ω)) ∂KaneNelson.stdGauss ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hXm_ae] with ω hω
      rw [hhs ω, hω]
    rw [hcongr1]
    have hjoint : Measurable (fun p : Ω × ℝ => ENNReal.ofReal (Real.exp ((p.2 / Real.sqrt 2) * Xm p.1))) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp
          ((measurable_snd.div_const _).mul (hXm_meas.comp measurable_fst)))
    rw [lintegral_lintegral_swap hjoint.aemeasurable]
    have hinner : ∀ g : ℝ,
        ∫⁻ ω, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * Xm ω)) ∂μ ≤
          ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) := by
      intro g
      have hcongr2 : ∫⁻ ω, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * Xm ω)) ∂μ =
          ∫⁻ ω, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * X ω)) ∂μ := by
        refine lintegral_congr_ae ?_
        filter_upwards [hXm_ae] with ω hω; rw [hω]
      rw [hcongr2]
      have hmgf := hX_sg.mgf_le (g / Real.sqrt 2)
      have hint_g := hX_sg.integrable_exp_mul (g / Real.sqrt 2)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_g
        (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq : ((1 : NNReal) : ℝ) * (g / Real.sqrt 2) ^ 2 / 2 = (1 / 4 : ℝ) * g ^ 2 := by
        push_cast; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
      rw [ProbabilityTheory.mgf] at hmgf
      exact hmgf.trans_eq (congrArg Real.exp hsq)
    calc ∫⁻ g : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp ((g / Real.sqrt 2) * Xm ω)) ∂μ ∂KaneNelson.stdGauss
        ≤ ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * g ^ 2)) ∂KaneNelson.stdGauss :=
          lintegral_mono hinner
      _ = ENNReal.ofReal (∫ g : ℝ, Real.exp ((1 / 4 : ℝ) * g ^ 2) ∂KaneNelson.stdGauss) :=
          (ofReal_integral_eq_lintegral_ofReal
            (KaneNelson.integrable_exp_quad_stdGauss (a := 1 / 4) (by norm_num))
            (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)).symm
      _ = ENNReal.ofReal (Real.sqrt 2) := by
          rw [KaneNelson.integral_exp_quad_stdGauss (a := 1 / 4) (by norm_num)]
          congr 1
          have h1 : (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
          rw [h1, Real.sqrt_div (by norm_num), Real.sqrt_one, one_div_one_div]
  have hf_ae : AEMeasurable (fun ω => Real.exp (X ω ^ 2 / 4)) μ :=
    Real.continuous_exp.measurable.comp_aemeasurable ((hX_meas.pow_const 2).div_const 4)
  have hint : Integrable (fun ω => Real.exp (X ω ^ 2 / 4)) μ := by
    refine ⟨hf_ae.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hlint

/-- Odd-power and 4th-moment identities for a single `χ` entry: `E[χ³] = 0` and `E[χ⁴] = 1/2`. -/
theorem IsChiEntry.moments_three_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : IsChiEntry X μ) :
    (∫ ω, X ω ^ 3 ∂μ = 0) ∧ (∫ ω, X ω ^ 4 ∂μ = 1 / 2) := by
  have h3_ae : (fun ω => X ω ^ 3) =ᵐ[μ] X := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have h4_ae : (fun ω => X ω ^ 4) =ᵐ[μ] (fun ω => X ω ^ 2) := by
    filter_upwards [h.mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  exact ⟨by rw [integral_congr_ae h3_ae, h.mean_zero],
         by rw [integral_congr_ae h4_ae, h.snd_moment]⟩

/-- Second and fourth moments of a `χ` row inner product: `E[⟨r, u⟩²] = 1/2` and `E[⟨r, u⟩⁴] ≤ 3/4`
for any unit vector `u` (`∑ u_j² = 1`). -/
theorem chi_row_snd_fourth_moments {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (u : Fin m → ℝ) (hu : ∑ j : Fin m, u j ^ 2 = 1) (i : Fin n) :
    let X : Ω → ℝ := fun ω => ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j
    Integrable (fun ω => X ω ^ 2) μ ∧
    Integrable (fun ω => X ω ^ 4) μ ∧
    ∫ ω, X ω ^ 2 ∂μ = 1 / 2 ∧
    ∫ ω, X ω ^ 4 ∂μ ≤ 3 / 4 := by
  intro X
  let C : Fin m → Ω → ℝ := fun j ω => ((J ω i j : ℤ) : ℝ)
  have hC_chi : ∀ j, IsChiEntry (C j) μ := fun j => hJ.entry (i, j)
  have hC_ind : iIndepFun C μ := by
    have hg : Function.Injective (fun j : Fin m => (i, j)) := fun _ _ h => congrArg Prod.snd h
    simpa [C] using hJ.indep.precomp hg
  have hC_bdd : ∀ j, ∀ᵐ ω ∂μ, |C j ω| ≤ 1 := fun j => by
    filter_upwards [(hC_chi j).mem] with ω hω
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
  have hX_ae : AEMeasurable X μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun j _ => (hC_chi j).aemeasurable.mul_const (u j)
  have hX_bdd : ∀ᵐ ω ∂μ, |X ω| ≤ ∑ j : Fin m, |u j| := by
    filter_upwards [ae_all_iff.mpr hC_bdd] with ω hω
    calc |∑ j : Fin m, C j ω * u j|
        ≤ ∑ j : Fin m, |C j ω * u j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, |u j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hω j)
  set M : ℝ := ∑ j : Fin m, |u j|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX2_int : Integrable (fun ω => X ω ^ 2) μ := by
    refine Integrable.mono' (integrable_const (M ^ 2)) (hX_ae.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hX_bdd] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (X ω)]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hX4_int : Integrable (fun ω => X ω ^ 4) μ := by
    refine Integrable.mono' (integrable_const (M ^ 4)) (hX_ae.pow_const 4).aestronglyMeasurable ?_
    filter_upwards [hX_bdd] with ω hω
    rw [Real.norm_of_nonneg (by positivity)]
    have h2 : X ω ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (X ω)]; exact pow_le_pow_left₀ (abs_nonneg _) hω 2
    nlinarith [sq_nonneg (X ω), sq_nonneg M, h2]
  -- Helper: integral of product of powers of `C` over `k` indices.
  have hC_int : ∀ (j : Fin m) (k : ℕ), Integrable (fun ω => C j ω ^ k) μ := fun j k => by
    refine Integrable.mono' (integrable_const 1) ((hC_chi j).aemeasurable.pow_const k).aestronglyMeasurable ?_
    filter_upwards [hC_bdd j] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hω
  have hpair_zero : ∀ {a b : Fin m}, a ≠ b → ∫ ω, C a ω * C b ω ∂μ = 0 := by
    intro a b hab
    have hind := hC_ind.indepFun hab
    rw [hind.integral_fun_mul_eq_mul_integral (hC_chi a).aemeasurable.aestronglyMeasurable
      (hC_chi b).aemeasurable.aestronglyMeasurable, (hC_chi a).mean_zero, zero_mul]
  -- Second moment: `E[X²] = ∑ⱼ uⱼ² E[Cⱼ²] = 1/2`.
  have hE2 : ∫ ω, X ω ^ 2 ∂μ = 1 / 2 := by
    have hexp : ∀ ω, X ω ^ 2 = ∑ a : Fin m, ∑ b : Fin m, (u a * u b) * (C a ω * C b ω) := by
      intro ω
      simp only [X, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have hint_ab : ∀ a b : Fin m, Integrable (fun ω => (u a * u b) * (C a ω * C b ω)) μ := by
      intro a b
      refine Integrable.mono' (integrable_const |u a * u b|)
        (((hC_chi a).aemeasurable.mul (hC_chi b).aemeasurable).const_mul _).aestronglyMeasurable ?_
      filter_upwards [hC_bdd a, hC_bdd b] with ω ha hb
      rw [Real.norm_eq_abs, abs_mul, abs_mul (C a ω) (C b ω)]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ ha (abs_nonneg _) hb)
    simp_rw [hexp]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hint_ab a b]
    have hinner : ∀ a : Fin m,
        ∫ ω, ∑ b : Fin m, (u a * u b) * (C a ω * C b ω) ∂μ = (1 / 2 : ℝ) * u a ^ 2 := by
      intro a
      rw [integral_finsetSum _ fun b _ => hint_ab a b]
      rw [Finset.sum_eq_single a]
      · rw [integral_const_mul]
        have hsq : (fun ω => C a ω * C a ω) = fun ω => C a ω ^ 2 := by funext ω; ring
        rw [hsq, (hC_chi a).snd_moment]; ring
      · intro b _ hba
        rw [integral_const_mul, hpair_zero hba.symm, mul_zero]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    simp_rw [hinner, ← Finset.mul_sum, hu, mul_one]
  -- Fourth moment by clean induction on subsets `S ⊆ Finset.univ`!
  -- Key identity: if `Z` is independent of `C a`, mean-zero (`E[Z] = 0`, `E[Z³]` not needed, wait:
  -- `E[(Z + u_a C_a)⁴] = E[Z⁴] + 6 u_a² E[Z²] E[C_a²] + u_a⁴ E[C_a⁴]`, since `E[C_a] = E[C_a³] = 0`!
  -- That inductive proof is 20 lines and COMPLETELY avoids 4-index case analysis!!
  have hind_sub : ∀ (S : Finset (Fin m)),
      let Z : Ω → ℝ := fun ω => ∑ j ∈ S, C j ω * u j
      (∫ ω, Z ω ^ 2 ∂μ = (1 / 2 : ℝ) * ∑ j ∈ S, u j ^ 2) ∧
      (∫ ω, Z ω ^ 4 ∂μ = (3 / 4 : ℝ) * (∑ j ∈ S, u j ^ 2) ^ 2 - (1 / 4 : ℝ) * ∑ j ∈ S, u j ^ 4) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      let ZT : Ω → ℝ := fun ω => ∑ j ∈ T, C j ω * u j
      let Z' : Ω → ℝ := fun ω => ∑ j ∈ insert a T, C j ω * u j
      have hZ'_eq : ∀ ω, Z' ω = ZT ω + u a * C a ω := by
        intro ω; simp [Z', ZT, Finset.sum_insert ha, add_comm, mul_comm]
      have hInd_aT : IndepFun (C a) ZT μ := by
        have hdisj : Disjoint ({a} : Finset (Fin m)) T := Finset.disjoint_singleton_left.mpr ha
        have hFT := hC_ind.indepFun_finset₀ {a} T hdisj (fun j => (hC_chi j).aemeasurable)
        let g1 : (({a} : Finset (Fin m)) → ℝ) → ℝ := fun f => f ⟨a, Finset.mem_singleton_self a⟩
        let g2 : (T → ℝ) → ℝ := fun f => ∑ j : T, f j * u j.1
        have hg2_meas : Measurable g2 :=
          Finset.measurable_sum (Finset.univ : Finset T) fun j _ =>
            (measurable_pi_apply j).mul measurable_const
        have hcomp := hFT.comp (measurable_pi_apply ⟨a, Finset.mem_singleton_self a⟩) hg2_meas
        have h1eq : (fun ω => C a ω) = fun ω => g1 (fun j : ({a} : Finset (Fin m)) => C j.1 ω) := rfl
        have h2eq : ZT = fun ω => g2 (fun j : T => C j.1 ω) := by
          funext ω; dsimp only [ZT, g2]
          exact (Finset.sum_coe_sort T (fun j => C j ω * u j)).symm
        simpa [Function.comp_def, h1eq, h2eq] using hcomp
      have hZT_ae : AEMeasurable ZT μ :=
        Finset.aemeasurable_fun_sum T fun j _ => (hC_chi j).aemeasurable.mul_const (u j)
      have hZT_bdd : ∀ᵐ ω ∂μ, |ZT ω| ≤ ∑ j ∈ T, |u j| := by
        filter_upwards [ae_all_iff.mpr hC_bdd] with ω hω
        calc |∑ j ∈ T, C j ω * u j|
            ≤ ∑ j ∈ T, |C j ω * u j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ T, |u j| := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hω j)
      have hZT_int : ∀ k : ℕ, Integrable (fun ω => ZT ω ^ k) μ := fun k => by
        refine Integrable.mono' (integrable_const ((∑ j ∈ T, |u j|) ^ k))
          (hZT_ae.pow_const k).aestronglyMeasurable ?_
        filter_upwards [hZT_bdd] with ω hω
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hω k
      have hprod_int : ∀ k l : ℕ, Integrable (fun ω => C a ω ^ k * ZT ω ^ l) μ := fun k l => by
        refine Integrable.mono' (integrable_const ((∑ j ∈ T, |u j|) ^ l))
          (((hC_chi a).aemeasurable.pow_const k).mul (hZT_ae.pow_const l)).aestronglyMeasurable ?_
        filter_upwards [hC_bdd a, hZT_bdd] with ω ha' hT'
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
        calc |C a ω| ^ k * |ZT ω| ^ l
            ≤ 1 * (∑ j ∈ T, |u j|) ^ l :=
              mul_le_mul (pow_le_one₀ (abs_nonneg _) ha')
                (pow_le_pow_left₀ (abs_nonneg _) hT' l) (by positivity) (by norm_num)
          _ = (∑ j ∈ T, |u j|) ^ l := one_mul _
      have hcross : ∀ k l : ℕ,
          ∫ ω, C a ω ^ k * ZT ω ^ l ∂μ = (∫ ω, C a ω ^ k ∂μ) * (∫ ω, ZT ω ^ l ∂μ) := by
        intro k l
        have hind_kl : IndepFun (fun ω => C a ω ^ k) (fun ω => ZT ω ^ l) μ :=
          hInd_aT.comp (measurable_id.pow_const k) (measurable_id.pow_const l)
        exact hind_kl.integral_fun_mul_eq_mul_integral
          ((hC_chi a).aemeasurable.pow_const k).aestronglyMeasurable
          (hZT_ae.pow_const l).aestronglyMeasurable
      have hm34 := IsChiEntry.moments_three_four (hC_chi a)
      have hE2' : ∫ ω, Z' ω ^ 2 ∂μ = (1 / 2 : ℝ) * ∑ j ∈ insert a T, u j ^ 2 := by
        have hpoly : ∀ ω, Z' ω ^ 2 =
            ZT ω ^ 2 + (2 * u a) * (C a ω ^ 1 * ZT ω ^ 1) + u a ^ 2 * (C a ω ^ 2) := by
          intro ω; rw [hZ'_eq ω]; ring
        simp_rw [hpoly]
        have hadd1 : Integrable (fun ω => ZT ω ^ 2 + (2 * u a) * (C a ω ^ 1 * ZT ω ^ 1)) μ :=
          (hZT_int 2).add ((hprod_int 1 1).const_mul _)
        rw [integral_add hadd1 ((hC_int a 2).const_mul _),
          integral_add (hZT_int 2) ((hprod_int 1 1).const_mul _),
          integral_const_mul, integral_const_mul, hcross 1 1]
        have hC1 : ∫ ω, C a ω ^ 1 ∂μ = 0 := by simpa using (hC_chi a).mean_zero
        rw [hC1, zero_mul, mul_zero, add_zero, (hC_chi a).snd_moment, ih.1, Finset.sum_insert ha]
        ring
      have hE4' : ∫ ω, Z' ω ^ 4 ∂μ =
          (3 / 4 : ℝ) * (∑ j ∈ insert a T, u j ^ 2) ^ 2 - (1 / 4 : ℝ) * ∑ j ∈ insert a T, u j ^ 4 := by
        have hpoly : ∀ ω, Z' ω ^ 4 =
            (((ZT ω ^ 4 + (4 * u a) * (C a ω ^ 1 * ZT ω ^ 3))
              + (6 * u a ^ 2) * (C a ω ^ 2 * ZT ω ^ 2))
              + (4 * u a ^ 3) * (C a ω ^ 3 * ZT ω ^ 1))
              + u a ^ 4 * (C a ω ^ 4) := by
          intro ω; rw [hZ'_eq ω]; ring
        simp_rw [hpoly]
        have hi1 : Integrable (fun ω => ZT ω ^ 4 + (4 * u a) * (C a ω ^ 1 * ZT ω ^ 3)) μ :=
          (hZT_int 4).add ((hprod_int 1 3).const_mul _)
        have hi2 : Integrable (fun ω => (ZT ω ^ 4 + (4 * u a) * (C a ω ^ 1 * ZT ω ^ 3)) +
            (6 * u a ^ 2) * (C a ω ^ 2 * ZT ω ^ 2)) μ :=
          hi1.add ((hprod_int 2 2).const_mul _)
        have hi3 : Integrable (fun ω => ((ZT ω ^ 4 + (4 * u a) * (C a ω ^ 1 * ZT ω ^ 3)) +
            (6 * u a ^ 2) * (C a ω ^ 2 * ZT ω ^ 2)) +
            (4 * u a ^ 3) * (C a ω ^ 3 * ZT ω ^ 1)) μ :=
          hi2.add ((hprod_int 3 1).const_mul _)
        rw [integral_add hi3 ((hC_int a 4).const_mul _),
          integral_add hi2 ((hprod_int 3 1).const_mul _),
          integral_add hi1 ((hprod_int 2 2).const_mul _),
          integral_add (hZT_int 4) ((hprod_int 1 3).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
          hcross 1 3, hcross 2 2, hcross 3 1]
        have hC1 : ∫ ω, C a ω ^ 1 ∂μ = 0 := by simpa using (hC_chi a).mean_zero
        rw [hC1, hm34.1, hm34.2, (hC_chi a).snd_moment, ih.1, ih.2,
          Finset.sum_insert ha, Finset.sum_insert ha]
        ring
      exact ⟨hE2', hE4'⟩
  have hE4_eq := (hind_sub Finset.univ).2
  have hS4_nn : 0 ≤ ∑ j : Fin m, u j ^ 4 := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨hX2_int, hX4_int, hE2, ?_⟩
  have : ∫ ω, X ω ^ 4 ∂μ = (3 / 4 : ℝ) * 1 ^ 2 - (1 / 4 : ℝ) * ∑ j : Fin m, u j ^ 4 := by
    simpa [X, hu] using hE4_eq
  linarith

/-- Per-row lower Laplace bound: `E[exp(-(2/3) * (⟨r, u⟩)²)] ≤ 5 / 6` for any unit vector `u`. -/
theorem chi_row_exp_neg_two_thirds_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) (i : Fin n) :
    Integrable (fun ω => Real.exp (-(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2)) μ ∧
    ∫ ω, Real.exp (-(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2) ∂μ ≤ 5 / 6 := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div]
    change sqNorm w / l2Norm w ^ 2 = 1
    rw [l2Norm_sq, div_self hsq_pos.ne']
  have hX_eq : ∀ ω, rowInner J w i ω / l2Norm w = ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j := by
    intro ω
    simp only [rowInner, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div, u]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hm := chi_row_snd_fourth_moments hJ u hu i
  let X : Ω → ℝ := fun ω => ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * u j
  have hX_ae : AEMeasurable (fun ω => Real.exp (-(2 / 3 : ℝ) * X ω ^ 2)) μ :=
    Real.continuous_exp.measurable.comp_aemeasurable
      (((((hJ.aemeasurable_rowInner w i).div_const (l2Norm w)).congr
        (Filter.Eventually.of_forall hX_eq)).pow_const 2).const_mul (-(2 / 3 : ℝ)))
  have hintX : Integrable (fun ω => Real.exp (-(2 / 3 : ℝ) * X ω ^ 2)) μ := by
    refine Integrable.mono' (integrable_const 1) hX_ae.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (X ω)])
  have hpt : ∀ ω, Real.exp (-(2 / 3 : ℝ) * X ω ^ 2) ≤
      1 - (2 / 3 : ℝ) * X ω ^ 2 + (2 / 9 : ℝ) * X ω ^ 4 := by
    intro ω
    have h1 := exp_neg_le_quad (u := (2 / 3 : ℝ) * X ω ^ 2) (by positivity)
    have hneg : -((2 / 3 : ℝ) * X ω ^ 2) = -(2 / 3 : ℝ) * X ω ^ 2 := by ring
    have hsq : ((2 / 3 : ℝ) * X ω ^ 2) ^ 2 / 2 = (2 / 9 : ℝ) * X ω ^ 4 := by ring
    linarith [h1, hneg ▸ h1, hsq]
  have hX2_int : Integrable (fun ω => X ω ^ 2) μ := hm.1
  have hX4_int : Integrable (fun ω => X ω ^ 4) μ := hm.2.1
  have hsub_int : Integrable (fun ω => 1 - (2 / 3 : ℝ) * X ω ^ 2) μ :=
    (integrable_const 1).sub (hX2_int.const_mul _)
  have hint_rhs : Integrable (fun ω => 1 - (2 / 3 : ℝ) * X ω ^ 2 + (2 / 9 : ℝ) * X ω ^ 4) μ :=
    hsub_int.add (hX4_int.const_mul _)
  have hint_le : ∫ ω, Real.exp (-(2 / 3 : ℝ) * X ω ^ 2) ∂μ ≤ 5 / 6 := by
    calc ∫ ω, Real.exp (-(2 / 3 : ℝ) * X ω ^ 2) ∂μ
        ≤ ∫ ω, (1 - (2 / 3 : ℝ) * X ω ^ 2 + (2 / 9 : ℝ) * X ω ^ 4) ∂μ :=
          integral_mono hintX hint_rhs hpt
      _ = 1 - (2 / 3 : ℝ) * (∫ ω, X ω ^ 2 ∂μ) + (2 / 9 : ℝ) * (∫ ω, X ω ^ 4 ∂μ) := by
          rw [integral_add hsub_int (hX4_int.const_mul _),
            integral_sub (integrable_const 1) (hX2_int.const_mul _),
            integral_const, integral_const_mul, integral_const_mul]
          simp
      _ ≤ 1 - (2 / 3 : ℝ) * (1 / 2) + (2 / 9 : ℝ) * (3 / 4) := by linarith [hm.2.2.1, hm.2.2.2]
      _ = 5 / 6 := by norm_num
  have hfun_eq : (fun ω => Real.exp (-(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2)) =
      fun ω => Real.exp (-(2 / 3 : ℝ) * X ω ^ 2) := funext fun ω => by rw [hX_eq ω]
  rw [hfun_eq]
  exact ⟨hintX, hint_le⟩

/-- **Integer upper tail for `IsChiMatrix` (`β = 2√n`):**
`Pr[2√n < ‖Jw‖₂ / ‖w‖₂] ≤ (√2 * exp(-1))^n`. -/
theorem chi_integer_upper_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | 2 * Real.sqrt (n : ℝ) < normRatio J w ω} ≤
      (Real.sqrt 2 * Real.exp (-1)) ^ n := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let f : Fin n → Ω → ℝ := fun i ω => Real.exp ((rowInner J w i ω / l2Norm w) ^ 2 / 4)
  have hf_ind : iIndepFun f μ := by
    let g : ℤ → ℝ := fun z => Real.exp (((z : ℝ) / l2Norm w) ^ 2 / 4)
    have hcomp := (hJ.iIndepFun_projCoord w).comp (fun _ => g) (fun _ => Measurable.of_discrete)
    exact hcomp
  have hf_int : ∀ i, Integrable (f i) μ := fun i => (chi_row_exp_sq_div_four_le hJ hw i).1
  have hf_le : ∀ i, ∫ ω, f i ω ∂μ ≤ Real.sqrt 2 := fun i => (chi_row_exp_sq_div_four_le hJ hw i).2
  have hprod_int : Integrable (fun ω => ∏ i : Fin n, f i ω) μ := by
    let U : ℝ := (∑ j : Fin m, |(w j : ℝ)|) / l2Norm w
    let C_row : ℝ := Real.exp (U ^ 2 / 4)
    refine Integrable.of_bound
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => (hf_int i).aemeasurable).aestronglyMeasurable
      (C_row ^ n) ?_
    have hae_all : ∀ᵐ ω ∂μ, ∀ (i : Fin n) (j : Fin m), |((J ω i j : ℤ) : ℝ)| ≤ 1 := by
      refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
      filter_upwards [(hJ.entry (i, j)).mem] with ω hω
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
      rcases hω with h1 | h1 | h1 <;> rw [h1] <;> norm_num
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    have hrow_le : ∀ i : Fin n, f i ω ≤ C_row := by
      intro i
      refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
      have habs : |rowInner J w i ω / l2Norm w| ≤ U := by
        rw [abs_div, abs_of_pos hnorm_pos]
        refine div_le_div_of_nonneg_right ?_ hnorm_pos.le
        simp only [rowInner, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hω i j))
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc ∏ i : Fin n, f i ω
        ≤ ∏ _i : Fin n, C_row := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun i _ => hrow_le i
      _ = C_row ^ n := by simp [Finset.prod_const]
  have hprod_eq : ∫ ω, (∏ i : Fin n, f i ω) ∂μ = ∏ i : Fin n, ∫ ω, f i ω ∂μ :=
    hf_ind.integral_fun_prod_eq_prod_integral (fun i => (hf_int i).aestronglyMeasurable)
  have hprod_le : ∫ ω, (∏ i : Fin n, f i ω) ∂μ ≤ (Real.sqrt 2) ^ n := by
    rw [hprod_eq]
    calc ∏ i : Fin n, ∫ ω, f i ω ∂μ
        ≤ ∏ _i : Fin n, Real.sqrt 2 :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            (fun i _ => hf_le i)
      _ = (Real.sqrt 2) ^ n := by simp
  have hsub : {ω | 2 * Real.sqrt (n : ℝ) < normRatio J w ω} ⊆
      {ω | Real.exp (n : ℝ) ≤ ∏ i : Fin n, f i ω} := by
    intro ω hω
    change Real.exp (n : ℝ) ≤ ∏ i : Fin n, Real.exp ((rowInner J w i ω / l2Norm w) ^ 2 / 4)
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i : Fin n, (rowInner J w i ω / l2Norm w) ^ 2 / 4 =
        sqNorm (proj J w ω) / (4 * sqNorm w) := by
      simp only [rowInner, sqNorm, div_pow, l2Norm_sq]
      rw [← Finset.sum_div, ← Finset.sum_div]
      ring
    rw [hsum, le_div_iff₀ (by positivity)]
    have h1 : 2 * Real.sqrt (n : ℝ) < l2Norm (proj J w ω) / l2Norm w := hω
    have h2 : 2 * Real.sqrt (n : ℝ) * l2Norm w < l2Norm (proj J w ω) := by
      rwa [lt_div_iff₀ hnorm_pos] at h1
    have hnn_lhs : 0 ≤ 2 * Real.sqrt (n : ℝ) * l2Norm w := by positivity
    have hsq : (2 * Real.sqrt (n : ℝ) * l2Norm w) ^ 2 ≤ l2Norm (proj J w ω) ^ 2 := by
      nlinarith [h2, hnn_lhs, l2Norm_nonneg (proj J w ω)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), l2Norm_sq, l2Norm_sq] at hsq
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (n : ℝ))
  have hpos : 0 < Real.exp (n : ℝ) := Real.exp_pos _
  have hdiv : μ.real {ω | 2 * Real.sqrt (n : ℝ) < normRatio J w ω} ≤
      (Real.sqrt 2) ^ n / Real.exp (n : ℝ) := by
    rw [le_div_iff₀' hpos]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans hprod_le)
  have hpow : (Real.sqrt 2) ^ n / Real.exp (n : ℝ) = (Real.sqrt 2 * Real.exp (-1)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_neg_one, Real.exp_neg, div_eq_mul_inv]
  rwa [hpow] at hdiv

/-- **Integer lower tail for `IsChiMatrix` (`α = √n / 4`):**
`Pr[‖Jw‖₂ / ‖w‖₂ ≤ √n / 4] ≤ (exp(1/24) * (5/6))^n`. -/
theorem chi_integer_lower_tail {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) {w : Fin m → ℤ} (hw : w ≠ 0) :
    μ.real {ω | normRatio J w ω ≤ Real.sqrt (n : ℝ) / 4} ≤
      (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr hsq_pos
  let f : Fin n → Ω → ℝ := fun i ω =>
    Real.exp (-(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2)
  have hf_ind : iIndepFun f μ := by
    let g : ℤ → ℝ := fun z => Real.exp (-(2 / 3 : ℝ) * ((z : ℝ) / l2Norm w) ^ 2)
    exact (hJ.iIndepFun_projCoord w).comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hf_int : ∀ i, Integrable (f i) μ := fun i => (chi_row_exp_neg_two_thirds_le hJ hw i).1
  have hf_le : ∀ i, ∫ ω, f i ω ∂μ ≤ 5 / 6 := fun i => (chi_row_exp_neg_two_thirds_le hJ hw i).2
  have hprod_int : Integrable (fun ω => ∏ i : Fin n, f i ω) μ := by
    refine Integrable.of_bound
      (Finset.aemeasurable_fun_prod Finset.univ fun i _ => (hf_int i).aemeasurable).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun i _ =>
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (rowInner J w i ω / l2Norm w)])
  have hprod_eq : ∫ ω, (∏ i : Fin n, f i ω) ∂μ = ∏ i : Fin n, ∫ ω, f i ω ∂μ :=
    hf_ind.integral_fun_prod_eq_prod_integral (fun i => (hf_int i).aestronglyMeasurable)
  have hprod_le : ∫ ω, (∏ i : Fin n, f i ω) ∂μ ≤ (5 / 6 : ℝ) ^ n := by
    rw [hprod_eq]
    calc ∏ i : Fin n, ∫ ω, f i ω ∂μ
        ≤ ∏ _i : Fin n, (5 / 6 : ℝ) :=
          Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => (Real.exp_pos _).le)
            (fun i _ => hf_le i)
      _ = (5 / 6 : ℝ) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | normRatio J w ω ≤ Real.sqrt (n : ℝ) / 4} ⊆
      {ω | Real.exp (-(n : ℝ) / 24) ≤ ∏ i : Fin n, f i ω} := by
    intro ω hω
    change Real.exp (-(n : ℝ) / 24) ≤
      ∏ i : Fin n, Real.exp (-(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2)
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum : ∑ i : Fin n, -(2 / 3 : ℝ) * (rowInner J w i ω / l2Norm w) ^ 2 =
        -(2 / 3 : ℝ) * (sqNorm (proj J w ω) / sqNorm w) := by
      simp only [rowInner, sqNorm, div_pow, l2Norm_sq]
      rw [← Finset.mul_sum, ← Finset.sum_div]
    rw [hsum]
    have h1 : l2Norm (proj J w ω) / l2Norm w ≤ Real.sqrt (n : ℝ) / 4 := hω
    have h2 : l2Norm (proj J w ω) ≤ (Real.sqrt (n : ℝ) / 4) * l2Norm w := by
      rwa [div_le_iff₀ hnorm_pos] at h1
    have hsq : sqNorm (proj J w ω) ≤ (n : ℝ) / 16 * sqNorm w := by
      have := mul_self_le_mul_self (l2Norm_nonneg (proj J w ω)) h2
      rw [← sq, l2Norm_sq, ← sq, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), l2Norm_sq] at this
      linarith
    have hrat : sqNorm (proj J w ω) / sqNorm w ≤ (n : ℝ) / 16 := by
      rw [div_le_iff₀ hsq_pos]; exact hsq
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (-(n : ℝ) / 24))
  have hpos : 0 < Real.exp (-(n : ℝ) / 24) := Real.exp_pos _
  have hdiv : μ.real {ω | normRatio J w ω ≤ Real.sqrt (n : ℝ) / 4} ≤
      (5 / 6 : ℝ) ^ n / Real.exp (-(n : ℝ) / 24) := by
    rw [le_div_iff₀' hpos]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos.le).trans (hmarkov.trans hprod_le)
  have hpow : (5 / 6 : ℝ) ^ n / Real.exp (-(n : ℝ) / 24) =
      (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n := by
    rw [mul_pow, ← Real.exp_nat_mul, div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  rwa [hpow] at hdiv

/-! ### 3. Three-regime modular soundness for `IsChiMatrix` -/

/-- **Regime 1 (Peaked) per-row bound (`≤ 1 / 2`) for `IsChiMatrix`, valid for every `q > 0`
(including the even-`q` endpoint `|w j₀| = q / 2`).** -/
theorem chi_peaked_perRow_le_half {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m q : ℕ} (hq : 0 < q)
    {J : Ω → Matrix (Fin n) (Fin m) ℤ} (hJ : IsChiMatrix J μ)
    (w : Fin m → ℤ) (i : Fin n) (j0 : Fin m) {c : ℝ}
    (hw_le : |(w j0 : ℝ)| ≤ (q : ℝ) / 2) (hw_gt : 2 * c < |(w j0 : ℝ)|) :
    μ.real {ω | |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c} ≤ 1 / 2 := by
  classical
  let X0 : Ω → ℝ := fun ω => ((J ω i j0 : ℤ) : ℝ)
  let rest : Ω → ℤ := fun ω => ∑ j ∈ Finset.univ.erase j0, J ω i j * w j
  have hX0_chi : IsChiEntry X0 μ := hJ.entry (i, j0)
  have hrow_split : ∀ ω, projCoord J w i ω = rest ω + J ω i j0 * w j0 := by
    intro ω
    simp only [projCoord, proj, Matrix.mulVec, dotProduct, rest]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0), add_comm]
  -- Independence of `X0` and `rest` via `indepFun_finset₀` on `{ (i, j0) }` vs `{(i, j) | j ≠ j0}`:
  have hInd_rest : IndepFun X0 rest μ := by
    let U : Finset (Fin n × Fin m) := {(i, j0)}
    let V : Finset (Fin n × Fin m) := (Finset.univ.erase j0).image (fun j => (i, j))
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_singleton_left]
      intro hmem
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hmem
      exact (Finset.mem_erase.mp hj).1 (congrArg Prod.snd heq)
    have hUV := hJ.indep.indepFun_finset₀ U V hdisj (fun p => (hJ.entry p).aemeasurable)
    let gU : (U → ℝ) → ℝ := fun f => f ⟨(i, j0), Finset.mem_singleton_self _⟩
    let gV : (V → ℝ) → ℤ := fun f =>
      ⌊∑ j : Finset.univ.erase j0,
        f ⟨(i, j.1), Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩⟩ * (w j.1 : ℝ)⌋
    have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
      intro s _
      have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
        exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
          fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
      rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
    have hgV : Measurable gV := hfloorMeas.comp (Finset.measurable_sum _ fun j _ =>
      (measurable_pi_apply _).mul_const _)
    have hcomp := hUV.comp (measurable_pi_apply ⟨(i, j0), Finset.mem_singleton_self _⟩) hgV
    have hVeq : (fun ω => gV (fun p : V => ((J ω p.1.1 p.1.2 : ℤ) : ℝ))) = rest := by
      funext ω; dsimp only [gV, rest]
      have hcast : ∑ j : Finset.univ.erase j0, ((J ω i j.1 : ℤ) : ℝ) * (w j.1 : ℝ) =
          ((∑ j ∈ Finset.univ.erase j0, J ω i j * w j : ℤ) : ℝ) := by
        rw [← Finset.sum_coe_sort (Finset.univ.erase j0)]; push_cast; rfl
      rw [hcast, Int.floor_intCast]
    simpa [Function.comp_def, gU, hVeq, X0] using hcomp
  -- Partition by whether `rest ω` is already inside `[-c, c] mod q`!
  let A : Set ℤ := {a | |(centeredMod q a : ℝ)| ≤ c}
  have hsub_ae : ∀ᵐ ω ∂μ,
      |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c →
        (rest ω ∈ A ∧ X0 ω = 0) ∨ (rest ω ∈ Aᶜ ∧ X0 ω ≠ 0) := by
    filter_upwards [hX0_chi.mem] with ω hω hpass
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    by_cases hA : rest ω ∈ A
    · left; refine ⟨hA, ?_⟩
      -- If `X0 ω = ±1`, then `|centeredMod q (rest + ±w j0)| ≤ c` and `|centeredMod q rest| ≤ c`
      -- forces `|centeredMod q (±w j0)| ≤ 2c`, contradicting `|w j0| > 2c`!
      rcases hω with hm1 | h0 | hp1
      · exfalso
        have hJ_eq : J ω i j0 = -1 := by dsimp only [X0] at hm1; exact_mod_cast hm1
        have hdiff : rest ω - (rest ω + J ω i j0 * w j0) = w j0 := by rw [hJ_eq]; ring
        have htri := KaneNelson.abs_centeredMod_sub_le hq (rest ω) (rest ω + J ω i j0 * w j0)
        rw [hdiff, abs_centeredMod_eq_of_abs_le_half_q hq hw_le] at htri
        rw [hrow_split ω] at hpass
        linarith [show |(centeredMod q (rest ω) : ℝ)| ≤ c from hA]
      · exact h0
      · exfalso
        have hJ_eq : J ω i j0 = 1 := by dsimp only [X0] at hp1; exact_mod_cast hp1
        have hdiff : (rest ω + J ω i j0 * w j0) - rest ω = w j0 := by rw [hJ_eq]; ring
        have htri := KaneNelson.abs_centeredMod_sub_le hq (rest ω + J ω i j0 * w j0) (rest ω)
        rw [hdiff, abs_centeredMod_eq_of_abs_le_half_q hq hw_le] at htri
        rw [hrow_split ω] at hpass
        linarith [show |(centeredMod q (rest ω) : ℝ)| ≤ c from hA]
    · right; refine ⟨hA, ?_⟩
      intro h0
      have hJ_eq : J ω i j0 = 0 := by dsimp only [X0] at h0; exact_mod_cast h0
      rw [hrow_split ω, hJ_eq, zero_mul, add_zero] at hpass
      exact hA hpass
  have hp0 : μ.real {ω | X0 ω = 0} = 1 / 2 := hX0_chi.prob_zero_eq_half
  have hpne0 : μ.real {ω | X0 ω ≠ 0} = 1 / 2 := by
    have hcomp : {ω | X0 ω ≠ 0} = (X0 ⁻¹' {0})ᶜ := rfl
    rw [hcomp, probReal_compl_eq_one_sub₀
      (hX0_chi.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 0))]
    change 1 - μ.real {ω | X0 ω = 0} = 1 / 2
    rw [hp0]; norm_num
  have h1 : μ.real ({ω | rest ω ∈ A} ∩ {ω | X0 ω = 0}) = (1 / 2) * μ.real {ω | rest ω ∈ A} := by
    have heq : ({ω | rest ω ∈ A} ∩ {ω | X0 ω = 0}) = (X0 ⁻¹' {0}) ∩ (rest ⁻¹' A) := by
      ext ω; simp [and_comm]
    rw [heq, measureReal_def,
      hInd_rest.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton 0) MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    change μ.real {ω | X0 ω = 0} * μ.real {ω | rest ω ∈ A} = _
    rw [hp0]
  have h2 : μ.real ({ω | rest ω ∈ Aᶜ} ∩ {ω | X0 ω ≠ 0}) = (1 / 2) * μ.real {ω | rest ω ∈ Aᶜ} := by
    have heq : ({ω | rest ω ∈ Aᶜ} ∩ {ω | X0 ω ≠ 0}) = (X0 ⁻¹' ({0}ᶜ)) ∩ (rest ⁻¹' Aᶜ) := by
      ext ω; simp [and_comm]
    rw [heq, measureReal_def,
      hInd_rest.measure_inter_preimage_eq_mul _ _ (MeasurableSet.singleton 0).compl MeasurableSet.of_discrete,
      ENNReal.toReal_mul]
    change μ.real {ω | X0 ω ≠ 0} * μ.real {ω | rest ω ∈ Aᶜ} = _
    rw [hpne0]
  have hrest_meas : AEMeasurable rest μ := by
    -- `rest = projCoord - J_ij0 * w_j0` or direct sum of a.e.-measurable integer coords:
    have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
      intro s _
      have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
        exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
          fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
      rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
    have hEq : rest = fun ω => ⌊∑ j ∈ Finset.univ.erase j0, ((J ω i j : ℤ) : ℝ) * (w j : ℝ)⌋ := by
      funext ω
      have hcast : ∑ j ∈ Finset.univ.erase j0, ((J ω i j : ℤ) : ℝ) * (w j : ℝ) =
          ((rest ω : ℤ) : ℝ) := by dsimp [rest]; push_cast; rfl
      rw [hcast, Int.floor_intCast]
    rw [hEq]
    exact hfloorMeas.comp_aemeasurable
      (Finset.aemeasurable_fun_sum (Finset.univ.erase j0) fun j _ =>
        (hJ.entry (i, j)).aemeasurable.mul_const (w j : ℝ))
  have hsumA : μ.real {ω | rest ω ∈ A} + μ.real {ω | rest ω ∈ Aᶜ} = 1 := by
    have hcomp : {ω | rest ω ∈ Aᶜ} = (rest ⁻¹' A)ᶜ := rfl
    rw [hcomp, probReal_compl_eq_one_sub₀
      (hrest_meas.nullMeasurableSet_preimage (MeasurableSet.of_discrete (s := A)))]
    change μ.real (rest ⁻¹' A) + (1 - μ.real (rest ⁻¹' A)) = 1
    ring
  calc μ.real {ω | |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c}
      ≤ μ.real (({ω | rest ω ∈ A} ∩ {ω | X0 ω = 0}) ∪ ({ω | rest ω ∈ Aᶜ} ∩ {ω | X0 ω ≠ 0})) := by
        simp only [measureReal_def]
        refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
        filter_upwards [hsub_ae] with ω hω hp; exact hω hp
    _ ≤ μ.real ({ω | rest ω ∈ A} ∩ {ω | X0 ω = 0}) +
        μ.real ({ω | rest ω ∈ Aᶜ} ∩ {ω | X0 ω ≠ 0}) := measureReal_union_le _ _
    _ = (1 / 2) * (μ.real {ω | rest ω ∈ A} + μ.real {ω | rest ω ∈ Aᶜ}) := by rw [h1, h2]; ring
    _ = 1 / 2 := by rw [hsumA, mul_one]

/-- **Sharp per-row Fejér bound for dense `IsChiMatrix`** using half-angle `π L c / q`. -/
theorem chi_row_fejer_bound_sharp {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (J : Ω → Matrix (Fin n) (Fin m) ℤ) (hJ : IsChiMatrix J μ)
    (w : Fin m → ℤ) (i : Fin n) {c : ℝ} (hc : 0 ≤ c)
    (hw_inf : ∀ j : Fin m, Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ c} ≤
      (1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : Ω → ℤ := fun ω => (proj J w) ω i
  have hSae : AEMeasurable S μ := by
    have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
      intro s _
      have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
        ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
        exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
          fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
      rw [hpre]; exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
    have hEq : S = fun ω => ⌊rowInner J w i ω⌋ := funext fun ω => by simp [S, rowInner]
    rw [hEq]; exact hfloorMeas.comp_aemeasurable (hJ.aemeasurable_rowInner w i)
  have hmarkov := measureReal_centeredMod_le_of_fejer_sharp (μ := μ) hSae hL hq hsmall
  have hg : Function.Injective (fun j : Fin m => ((i, j) : Fin n × Fin m)) :=
    fun _ _ h => by simpa using h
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
        (fun _ => measurable_const.mul measurable_id)
    have hXae : ∀ j, AEMeasurable (X j) μ := fun j =>
      (hJ.entry (i, j)).aemeasurable.const_mul _
    have hXsin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0 := fun j => (hJ.entry (i, j)).integral_sin _
    have harg : ∀ ω, (u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) = ∑ j : Fin m, X j ω := by
      intro ω
      simp only [S, proj, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, X,
        Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hprod := (Analytic.integral_cos_sin_sum_of_iIndepFun hXindep hXae hXsin Finset.univ).1
    have hrew : (fun ω => Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) =
        fun ω => Real.cos (∑ j : Fin m, X j ω) := funext fun ω => by rw [harg ω]
    rw [hrew, hprod]
    have hfac : ∀ j : Fin m, ∫ ω, Real.cos (X j ω) ∂μ =
        Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 := by
      intro j
      have heq := (hJ.entry (i, j)).integral_cos_eq_sq (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ))
      have hhalf : 2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ) / 2 =
          Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ) := by ring
      simpa [X, hhalf] using heq
    simp_rw [hfac]
    have hterm_le : ∀ j : Fin m,
        Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 ≤
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) := by
      intro j
      have hθ : |Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| ≤ Real.pi / 2 := by
        have h1 : |Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| =
            Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
            abs_of_nonneg (Nat.cast_nonneg u), abs_of_pos hqpos]
        rw [h1]
        have h2 : Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤
            Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) := by gcongr
        exact h2.trans (hw_inf j)
      have hcos_nn : 0 ≤ Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) :=
        Real.cos_nonneg_of_mem_Icc (abs_le.mp hθ)
      have hcos_le := Analytic.cos_le_exp_neg_sq_div_two hθ
      have hsq := mul_self_le_mul_self hcos_nn hcos_le
      rw [← sq, ← Real.exp_add] at hsq
      have hexp : -((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2) +
          -((Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2) =
          -(Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2) := by ring
      rwa [hexp] at hsq
    calc ∏ j : Fin m, Real.cos (Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2
        ≤ ∏ j : Fin m, Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) :=
          Finset.prod_le_prod (fun _ _ => sq_nonneg _) (fun j _ => hterm_le j)
      _ = Real.exp (∑ j : Fin m, -(Real.pi ^ 2 * (u : ℝ) ^ 2 * (w j : ℝ) ^ 2 / (q : ℝ) ^ 2)) :=
          (Real.exp_sum _ _).symm
      _ = Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
          congr 1; simp only [sqNorm, Finset.mul_sum, Finset.sum_div, Finset.sum_neg_distrib]
  -- Integrate `fejerKernel_eq_cos_sum` and drop `(L - u) / L ≤ 1`.
  have hfejer_int : ∫ ω, Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ ≤
      1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    have hrew : (fun ω => Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) =
        fun ω => 1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L,
          ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) :=
      funext fun ω => Analytic.fejerKernel_eq_cos_sum hL _
    rw [hrew]
    have hcos_int : ∀ u ∈ Finset.Ico 1 L,
        Integrable (fun ω => ((L - u : ℕ) : ℝ) *
          Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ)))) μ := fun u _ => by
      refine Integrable.mono' (integrable_const ((L - u : ℕ) : ℝ)) ?_ ?_
      · exact (Real.continuous_cos.measurable.comp_aemeasurable
          ((((measurable_const.mul (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ)))).div_const _).const_mul _).comp_aemeasurable hSae)).const_mul _ |>.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun ω => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one _)
    rw [integral_add (integrable_const 1) ((integrable_finsetSum _ hcos_int).const_mul _),
      integral_const, integral_const_mul, integral_finsetSum _ hcos_int]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have hsum_le : (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L,
          ∫ ω, ((L - u : ℕ) : ℝ) * Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        2 * ∑ u ∈ Finset.Ico 1 L,
          Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
      have hfactor : ∀ u ∈ Finset.Ico 1 L,
          (2 / (L : ℝ)) * ∫ ω, ((L - u : ℕ) : ℝ) *
            Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
          2 * Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
        intro u hu
        rw [integral_const_mul]
        have hLu_le : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L u)
        have h1 := mul_le_mul_of_nonneg_left (hcos_bound u hu) (Nat.cast_nonneg (L - u))
        have h2 : ((L - u : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
            (L : ℝ) * Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hLu_le (Real.exp_pos _).le
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 / (L : ℝ))
        have hcancel : (2 / (L : ℝ)) * ((L : ℝ) * Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) =
            2 * Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
          field_simp [hLpos.ne']
        rwa [hcancel] at h3
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_le_sum hfactor
    linarith
  have hden_pos : 0 < (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2 := by
    have harg_nn : 0 ≤ Real.pi * (L : ℝ) * c / (q : ℝ) := by positivity
    have hcos_pos : 0 < Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hsmall⟩
    positivity
  exact hmarkov.trans (div_le_div_of_nonneg_right hfejer_int hden_pos.le)

/-- **Elementary numerical bounds for the `n = max 8 ⌈8 log₂(1/κ)⌉` schedule.** -/
private theorem schedule_exp_bounds {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let n : ℕ := max 8 (Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))))
    8 ≤ n ∧
    (Real.sqrt 2 * Real.exp (-1)) ^ n + (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n ≤ κ ∧
    Real.exp (-(32 / 100 : ℝ) * (n : ℝ)) ≤ κ ∧
    2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) +
      (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n ≤ κ := by
  intro n
  have hn8 : 8 ≤ n := le_max_left _ _
  have hn8r : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn8
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hinv_gt1 : 1 < 1 / κ := (one_lt_div hκ0).mpr hκ1
  have hlog_pos : 0 < Real.log (1 / κ) := Real.log_pos hinv_gt1
  have h8log_le_n : 8 * (Real.log (1 / κ) / Real.log 2) ≤ (n : ℝ) := by
    have h1 : 8 * (Real.log (1 / κ) / Real.log 2) ≤
        (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) : ℝ) := Int.le_ceil _
    have hnn : 0 ≤ Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) :=
      Int.ceil_nonneg (by positivity)
    have h2 : (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) : ℝ) =
        ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    have h3 : ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast le_max_right 8 _
    linarith
  -- Key bridge: `Real.exp (-n * log 2 / 8) ≤ κ` (equivalently `(1/2)^(n/8) ≤ κ`), and
  -- for any `r ≥ 0` with `r ^ 5 ≤ 1 / 2`, we have `r ^ n ≤ (1 / 2) ^ (n / 5)`!
  -- Actually even simpler: compare directly in `Real.exp` using `Real.log 2 < 70 / 100`!
  have hlog2_lt : Real.log 2 < 70 / 100 := by
    have := Real.log_two_lt_d9; linarith
  have hn_log : Real.log (1 / κ) ≤ (n : ℝ) * Real.log 2 / 8 := by
    have h := (div_le_iff₀ hlog2_pos).mp (show Real.log (1 / κ) / Real.log 2 ≤ (n : ℝ) / 8 by linarith)
    linarith
  have hexp_half_le_κ : Real.exp (-(n : ℝ) * Real.log 2 / 8) ≤ κ := by
    have h1 : Real.exp (-Real.log (1 / κ)) = κ := by
      rw [Real.log_div one_ne_zero hκ0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log hκ0]
    rw [← h1]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Concrete elementary upper bounds on each base:
  have hbase_hi : Real.sqrt 2 * Real.exp (-1) ≤ 53 / 100 := by
    have hsqrt2 : Real.sqrt 2 ≤ 142 / 100 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
      have := Real.exp_one_gt_d9; linarith
    have hexp_neg : Real.exp (-1) ≤ 10 / 27 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    nlinarith [hsqrt2, hexp_neg, Real.sqrt_nonneg 2, Real.exp_pos (-1)]
  have hbase_lo : Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ) ≤ 87 / 100 := by
    -- `exp(1/24) ≤ 1 / (1 - 1/24) = 24 / 23` (from `1 - x ≤ exp(-x)` at `x = 1/24`!)
    have h1 : (23 / 24 : ℝ) ≤ Real.exp (-(1 / 24 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 24 : ℝ))]
    have h2 : Real.exp (1 / 24 : ℝ) ≤ 24 / 23 := by
      have hpos : (0 : ℝ) < Real.exp (-(1 / 24 : ℝ)) := Real.exp_pos _
      rw [show (1 / 24 : ℝ) = -(-(1 / 24 : ℝ)) by ring, Real.exp_neg]
      rw [inv_le_comm₀ hpos (by norm_num)]
      linarith
    nlinarith [h2]
  -- `87/100 = 1 + (-13/100) ≤ exp(-13/100)` and `53/100 = 1 + (-47/100) ≤ exp(-47/100)`.
  have h87_exp : (87 / 100 : ℝ) ≤ Real.exp (-(13 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(13 / 100 : ℝ))]
  have h53_exp : (53 / 100 : ℝ) ≤ Real.exp (-(47 / 100 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(47 / 100 : ℝ))]
  -- Factor out `E := exp(-n * log 2 / 8) ≤ κ`:
  -- `exp(-13/100 * n) ≤ (3/4) * E` and `exp(-47/100 * n) ≤ (1/4) * E`, and `3/4 + 1/4 = 1`.
  have hpow_lo : (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n ≤
      (3 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
    calc (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n
        ≤ (87 / 100 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase_lo n
      _ ≤ (Real.exp (-(13 / 100 : ℝ))) ^ n := pow_le_pow_left₀ (by norm_num) h87_exp n
      _ = Real.exp (-(13 / 100 : ℝ) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ = Real.exp (-(n : ℝ) * (13 / 100 - Real.log 2 / 8)) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(1 / 3 : ℝ)) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          nlinarith [hn8r, hlog2_lt]
      _ ≤ (3 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3 : ℝ) := by linarith [Real.add_one_le_exp (1 / 3 : ℝ)]
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
  have hexp47_le : Real.exp (-(47 / 100 : ℝ) * (n : ℝ)) ≤
      (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
    calc Real.exp (-(47 / 100 : ℝ) * (n : ℝ))
        = Real.exp (-(n : ℝ) * (47 / 100 - Real.log 2 / 8)) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-3 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
          nlinarith [hn8r, hlog2_lt]
      _ ≤ (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have h1 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith
  have hpow_hi : (Real.sqrt 2 * Real.exp (-1)) ^ n ≤
      (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
    calc (Real.sqrt 2 * Real.exp (-1)) ^ n
        ≤ (53 / 100 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hbase_hi n
      _ ≤ (Real.exp (-(47 / 100 : ℝ))) ^ n := pow_le_pow_left₀ (by norm_num) h53_exp n
      _ = Real.exp (-(47 / 100 : ℝ) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := hexp47_le
  have hwrap_le : 2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) ≤
      (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := by
    have h2n : 2 * (n : ℝ) ≤ Real.exp (2 * (n : ℝ)) := by linarith [Real.add_one_le_exp (2 * (n : ℝ))]
    calc 2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ))
        ≤ Real.exp (2 * (n : ℝ)) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_right h2n (Real.exp_pos _).le
      _ = Real.exp (-(5 / 2 : ℝ) * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(47 / 100 : ℝ) * (n : ℝ)) := Real.exp_le_exp.mpr (by nlinarith [hn8r])
      _ ≤ (1 / 4 : ℝ) * Real.exp (-(n : ℝ) * Real.log 2 / 8) := hexp47_le
  refine ⟨hn8, ?_, ?_, ?_⟩
  · nlinarith [hpow_hi, hpow_lo, hexp_half_le_κ, Real.exp_pos (-(n : ℝ) * Real.log 2 / 8)]
  · exact (Real.exp_le_exp.mpr (by nlinarith [hn8r, hlog2_lt])).trans hexp_half_le_κ
  · nlinarith [hwrap_le, hpow_lo, hexp_half_le_κ, Real.exp_pos (-(n : ℝ) * Real.log 2 / 8)]

/-- **Theorem A.7 (Asymptotic CLT-free scaling for dense `Bin₁` JL, 0 axioms).**
Resolves RoKoko [KLNOT26, Conjecture 1] unconditionally for every `κ ∈ (0, 1)` and `q > 0`. -/
theorem asymptotic_dense_jl {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    let n : ℕ := max 8 (Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))))
    let α : ℝ := Real.sqrt (n : ℝ) / 4
    let β : ℝ := 2 * Real.sqrt (n : ℝ)
    let b : ℝ := 64 * Real.sqrt (n : ℝ)
    ∀ (J : Ω → Matrix (Fin n) (Fin m) ℤ), IsChiMatrix J μ →
      (∀ w : Fin m → ℤ, w ≠ 0 →
        μ.real {ω | normRatio J w ω ∉ Set.Icc α β} ≤ κ) ∧
      (∀ (w : Fin m → ℤ) (θ : ℝ), 0 < θ → θ ≤ (q : ℝ) / b →
        (∀ j : Fin m, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2)) → θ ≤ l2Norm w →
        μ.real {ω | projModL2Norm J w q ω ≤ α * θ} ≤ κ) := by
  intro n α β b J hJ
  have hsched := schedule_exp_bounds hκ0 hκ1
  have hn8 : 8 ≤ n := hsched.1
  have hn_pos : 0 < n := by omega
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnr_pos
  constructor
  · -- Part 1: Two-sided integer norm preservation.
    intro w hw
    have hsub : {ω | normRatio J w ω ∉ Set.Icc α β} ⊆
        {ω | normRatio J w ω ≤ α} ∪ {ω | β < normRatio J w ω} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_Icc, not_and_or, not_le] at hω
      rcases hω with hlt | hgt
      · exact Or.inl hlt.le
      · exact Or.inr hgt
    calc μ.real {ω | normRatio J w ω ∉ Set.Icc α β}
        ≤ μ.real ({ω | normRatio J w ω ≤ α} ∪ {ω | β < normRatio J w ω}) := measureReal_mono hsub
      _ ≤ μ.real {ω | normRatio J w ω ≤ α} + μ.real {ω | β < normRatio J w ω} :=
          measureReal_union_le _ _
      _ ≤ (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n + (Real.sqrt 2 * Real.exp (-1)) ^ n :=
          add_le_add (chi_integer_lower_tail hJ hw) (chi_integer_upper_tail hJ hw)
      _ ≤ κ := by linarith [hsched.2.1]
  · -- Part 2: Three-regime modular soundness.
    intro w θ hθ hθq hw_bal hwθ
    have hw_ne : w ≠ 0 := by
      intro h0; have : l2Norm w = 0 := by rw [h0, l2Norm, sqNorm]; simp
      linarith
    let L : ℕ := Int.toNat (Int.ceil (16 * Real.sqrt (n : ℝ)))
    let c : ℝ := Real.sqrt (10 / 16 : ℝ) * θ
    have hL_ge : 16 * Real.sqrt (n : ℝ) ≤ (L : ℝ) := by
      have h1 : 16 * Real.sqrt (n : ℝ) ≤ (Int.ceil (16 * Real.sqrt (n : ℝ)) : ℝ) := Int.le_ceil _
      have hnn : 0 ≤ Int.ceil (16 * Real.sqrt (n : ℝ)) := Int.ceil_nonneg (by positivity)
      have h2 : (Int.ceil (16 * Real.sqrt (n : ℝ)) : ℝ) = (L : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      linarith
    have hL_lt : (L : ℝ) < 16 * Real.sqrt (n : ℝ) + 1 := by
      have h1 := Int.ceil_lt_add_one (16 * Real.sqrt (n : ℝ))
      have hnn : 0 ≤ Int.ceil (16 * Real.sqrt (n : ℝ)) := Int.ceil_nonneg (by positivity)
      have h2 : (Int.ceil (16 * Real.sqrt (n : ℝ)) : ℝ) = (L : ℝ) := by
        exact_mod_cast (Int.toNat_of_nonneg hnn).symm
      linarith
    have hL_pos : 0 < L := by
      have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
      exact_mod_cast this
    have hc_pos : 0 < c := by positivity
    have hsqrt10_lt : Real.sqrt (10 / 16 : ℝ) < 8 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h4Lc_lt_q : 4 * (L : ℝ) * c < (q : ℝ) := by
      have h8 : Real.sqrt 8 ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn8)
      have hsqrt8_gt : (28 / 10 : ℝ) < Real.sqrt 8 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hL_le : (L : ℝ) < 164 / 10 * Real.sqrt (n : ℝ) := by linarith
      have hc_lt : c < 8 / 10 * θ := by dsimp only [c]; nlinarith [hsqrt10_lt, hθ]
      have hθ_le : θ * (64 * Real.sqrt (n : ℝ)) ≤ (q : ℝ) := by
        rwa [le_div_iff₀ (by positivity)] at hθq
      nlinarith [hL_le, hc_lt, hθ_le, hθ, hsqrtn_pos, hL_ge]
    -- Helper: lift any per-row `≤ 1/2` bound to `Pr[‖Jw mod q‖₂ ≤ α θ] ≤ exp(-0.32 n) ≤ κ`!
    have hmarkov_lift :
        (∀ i : Fin n, μ.real {ω | |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ c} ≤ 1 / 2) →
        μ.real {ω | projModL2Norm J w q ω ≤ α * θ} ≤ κ := by
      intro hper
      let T : Fin n → Set ℤ := fun _ => {z | |(centeredMod q z : ℝ)| ≤ c}
      have hsub : {ω | projModL2Norm J w q ω ≤ α * θ} ⊆
          {ω | (1 / 2 + 4 / 10 : ℝ) * (n : ℝ) ≤
            ∑ i : Fin n, if projCoord J w i ω ∈ T i then (1 : ℝ) else 0} := by
        intro ω hω
        have hsq : ∑ i : Fin n, (|(centeredMod q (projCoord J w i ω) : ℝ)|) ^ 2 ≤
            (1 / 10 : ℝ) * (n : ℝ) * c ^ 2 := by
          have h1 : (projModL2Norm J w q ω) ^ 2 ≤ (α * θ) ^ 2 := by
            have hnn : 0 ≤ projModL2Norm J w q ω := l2Norm_nonneg _
            have hω' : projModL2Norm J w q ω ≤ α * θ := hω
            nlinarith [hnn, hω']
          have h2 : (projModL2Norm J w q ω) ^ 2 =
              ∑ i : Fin n, (|(centeredMod q (projCoord J w i ω) : ℝ)|) ^ 2 := by
            unfold projModL2Norm
            rw [l2Norm_sq]; unfold sqNorm
            refine Finset.sum_congr rfl fun i _ => by rw [sq_abs]; rfl
          have h3 : (α * θ) ^ 2 = (1 / 10 : ℝ) * (n : ℝ) * c ^ 2 := by
            dsimp only [α, c]
            rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), mul_pow,
              Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 16)]
            ring
          linarith
        have hcnt := markov_count_le (f := fun i => |(centeredMod q (projCoord J w i ω) : ℝ)|)
          (fun _ => abs_nonneg _) hc_pos hsq
        have heq_const : (1 / 2 + 4 / 10 : ℝ) = 9 / 10 := by norm_num
        rw [heq_const]; exact hcnt
      have hZmeas : ∀ i : Fin n, AEMeasurable (projCoord J w i) μ := fun i => by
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
      have hhoeff := hoeffding_bernoulli_sum_ge (hJ.iIndepFun_projCoord w) hZmeas (T := T)
        (fun _ => MeasurableSet.of_discrete) (p := 1 / 2) (t := 4 / 10) (by norm_num) hper
      have hexp_eq : -(2 * (4 / 10 : ℝ) ^ 2 * (n : ℝ)) = -(32 / 100 : ℝ) * (n : ℝ) := by ring
      rw [hexp_eq] at hhoeff
      exact (measureReal_mono hsub).trans (hhoeff.trans hsched.2.2.1)
    -- Exhaustive 3-regime split on `w`:
    by_cases hpeaked : ∃ j0 : Fin m, (q : ℝ) / (2 * (L : ℝ)) ≤ |(w j0 : ℝ)|
    · -- Regime 1 (Peaked)
      obtain ⟨j0, hj0⟩ := hpeaked
      refine hmarkov_lift fun i => ?_
      have hw_le : |(w j0 : ℝ)| ≤ (q : ℝ) / 2 :=
        abs_le.mpr ⟨by linarith [(hw_bal j0).1], (hw_bal j0).2⟩
      have hw_gt : 2 * c < |(w j0 : ℝ)| := by
        have h1 : 2 * c < (q : ℝ) / (2 * (L : ℝ)) := by
          rw [lt_div_iff₀ (by positivity)]; linarith [h4Lc_lt_q]
        linarith
      exact chi_peaked_perRow_le_half hq hJ w i j0 hw_le hw_gt
    · push Not at hpeaked
      by_cases hspread : (q : ℝ) / (6 * Real.sqrt (n : ℝ)) ≤ l2Norm w
      · -- Regime 2 (Spread)
        refine hmarkov_lift fun i => ?_
        have hw_inf : ∀ j : Fin m, Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
          intro j
          have hj := hpeaked j
          have h1 : |(w j : ℝ)| * (2 * (L : ℝ)) < (q : ℝ) := (lt_div_iff₀ (by positivity)).mp hj
          rw [div_le_iff₀ hqpos]
          nlinarith [h1, Real.pi_pos]
        have hsmall : Real.pi * (L : ℝ) * c / (q : ℝ) < Real.pi / 2 := by
          rw [div_lt_iff₀ hqpos]; nlinarith [h4Lc_lt_q, Real.pi_pos]
        have hfejer := chi_row_fejer_bound_sharp hL_pos hq J hJ w i hc_pos.le hw_inf hsmall
        have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2 := by
          have harg_le : Real.pi * (L : ℝ) * c / (q : ℝ) ≤ Real.pi / 4 := by
            rw [div_le_iff₀ hqpos]; nlinarith [h4Lc_lt_q, Real.pi_pos]
          have harg_nn : 0 ≤ Real.pi * (L : ℝ) * c / (q : ℝ) := by positivity
          have hcos1 := Real.cos_le_cos_of_nonneg_of_le_pi harg_nn
            (by linarith [Real.pi_pos]) harg_le
          rw [Real.cos_pi_div_four] at hcos1
          have hsq := mul_self_le_mul_self (by positivity) hcos1
          rw [← sq, ← sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq
          linarith
        have hsq_ge : (q : ℝ) ^ 2 / (36 * (n : ℝ)) ≤ sqNorm w := by
          have h1 : (q : ℝ) / (6 * Real.sqrt (n : ℝ)) ≤ l2Norm w := hspread
          have h2 := mul_self_le_mul_self (by positivity) h1
          rw [← sq, ← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), l2Norm_sq] at h2
          linarith
        have hsum_le : ∑ u ∈ Finset.Ico 1 L,
              Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
            (1 / 2 : ℝ) * (6 * Real.sqrt (n : ℝ) / Real.sqrt Real.pi) := by
          have ha_pos : 0 < Real.pi ^ 2 / (36 * (n : ℝ)) := by positivity
          have hmono : ∑ u ∈ Finset.Ico 1 L,
                Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
              ∑ u ∈ Finset.Ico 1 L, Real.exp (-(Real.pi ^ 2 / (36 * (n : ℝ)) * (u : ℝ) ^ 2)) := by
            refine Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_
            have hstep : Real.pi ^ 2 / (36 * (n : ℝ)) * (u : ℝ) ^ 2 ≤
                Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2 := by
              rw [le_div_iff₀ (sq_pos_of_pos hqpos)]
              have h1 := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ Real.pi ^ 2 * (u : ℝ) ^ 2)
              have h2 : Real.pi ^ 2 * (u : ℝ) ^ 2 * ((q : ℝ) ^ 2 / (36 * (n : ℝ))) =
                  Real.pi ^ 2 / (36 * (n : ℝ)) * (u : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
              linarith
            linarith
          have hg := fejer_gaussian_sum_le ha_pos L
          have hrad : Real.sqrt (Real.pi / (Real.pi ^ 2 / (36 * (n : ℝ)))) =
              6 * Real.sqrt (n : ℝ) / Real.sqrt Real.pi := by
            have h1 : Real.pi / (Real.pi ^ 2 / (36 * (n : ℝ))) = 36 * (n : ℝ) / Real.pi := by
              field_simp [Real.pi_pos.ne', hnr_pos.ne']
            rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
            have h36 : Real.sqrt 36 = 6 := by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h36]
          rw [hrad] at hg
          exact hmono.trans hg
        -- Final arithmetic: `(1 + 6√n / √π) / (L / 2) ≤ 1 / 2`!
        have hsqrt_pi : (177 / 100 : ℝ) < Real.sqrt Real.pi := by
          rw [Real.lt_sqrt (by norm_num)]
          have := Real.pi_gt_d2; nlinarith
        have hsqrt8_gt : (28 / 10 : ℝ) < Real.sqrt (n : ℝ) := by
          have h1 : (28 / 10 : ℝ) < Real.sqrt 8 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
          exact h1.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hn8))
        have hnum_le : 1 + 2 * ∑ u ∈ Finset.Ico 1 L,
              Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤
            4 * Real.sqrt (n : ℝ) := by
          have hdiv : 6 * Real.sqrt (n : ℝ) / Real.sqrt Real.pi < 6 * Real.sqrt (n : ℝ) / (177 / 100) :=
            div_lt_div_of_pos_left (by positivity) (by norm_num) hsqrt_pi
          linarith [hsum_le, hdiv, hsqrt8_gt]
        have hden_ge : 8 * Real.sqrt (n : ℝ) ≤
            (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2 := by
          nlinarith [hL_ge, hcos_ge, hsqrtn_pos]
        have hfin : (1 + 2 * ∑ u ∈ Finset.Ico 1 L,
              Real.exp (-(Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
            ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * c / (q : ℝ)) ^ 2) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith [hnum_le, hden_ge]
        exact hfejer.trans hfin
      · -- Regime 3 (Short: `‖w‖₂ < q / (6√n)`)
        push Not at hspread
        let E_wrap : Set Ω := {ω | ∃ i : Fin n, (q : ℝ) / 2 ≤ |rowInner J w i ω|}
        let E_lo : Set Ω := {ω | normRatio J w ω ≤ α}
        have hcov : {ω | projModL2Norm J w q ω ≤ α * θ} ⊆ E_lo ∪ E_wrap := by
          intro ω hω
          by_cases hwrap : ω ∈ E_wrap
          · exact Or.inr hwrap
          · left
            simp only [E_wrap, Set.mem_setOf_eq, not_exists, not_le] at hwrap
            have heq : projModL2Norm J w q ω = l2Norm (proj J w ω) := by
              unfold projModL2Norm l2Norm sqNorm
              congr 1; refine Finset.sum_congr rfl fun i _ => ?_
              dsimp only
              rw [KaneNelson.centeredMod_eq_self_of_abs_lt hq (hwrap i)]
            have h1 : l2Norm (proj J w ω) ≤ α * l2Norm w := by
              rw [← heq]; exact hω.trans (mul_le_mul_of_nonneg_left hwθ (by positivity))
            have hnorm_pos : 0 < l2Norm w := by rw [l2Norm]; exact Real.sqrt_pos.mpr (sqNorm_pos hw_ne)
            change l2Norm (proj J w ω) / l2Norm w ≤ α
            rwa [div_le_iff₀ hnorm_pos]
        have hwrap_prob : μ.real E_wrap ≤ 2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := by
          have hunion : E_wrap = ⋃ i : Fin n, {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|} := by
            ext ω; simp [E_wrap]
          rw [hunion]
          have hrow : ∀ i : Fin n,
              μ.real {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|} ≤
                2 * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := by
            intro i
            have hsg := n0_rowSubgaussian μ J hJ w i
            have hpos_tail := hsg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
            have hneg_tail := hsg.neg.measure_ge_le (ε := (q : ℝ) / 2) (by positivity)
            have hsub_abs : {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|} ⊆
                {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} ∪ {ω | (q : ℝ) / 2 ≤ -rowInner J w i ω} := by
              intro ω hω
              simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
              exact le_abs.mp hω
            have hsq_pos : 0 < sqNorm w := sqNorm_pos hw_ne
            have hsq_lt : sqNorm w < (q : ℝ) ^ 2 / (36 * (n : ℝ)) := by
              have h1 := mul_self_lt_mul_self (l2Norm_nonneg w) hspread
              rw [← sq, l2Norm_sq, ← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at h1
              linarith
            have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * ((sqNorm w).toNNReal : ℝ))) ≤
                Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := by
              rw [Real.coe_toNNReal _ (sqNorm_nonneg w)]
              apply Real.exp_le_exp.mpr
              have h1 : (9 / 2 : ℝ) * (n : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) := by
                rw [le_div_iff₀ (by positivity)]
                have h2 : 36 * (n : ℝ) * sqNorm w < (q : ℝ) ^ 2 := by
                  rwa [lt_div_iff₀ (by positivity), mul_comm] at hsq_lt
                linarith
              have hrew : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by ring
              rw [hrew]; linarith
            calc μ.real {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|}
                ≤ μ.real {ω | (q : ℝ) / 2 ≤ rowInner J w i ω} +
                  μ.real {ω | (q : ℝ) / 2 ≤ -rowInner J w i ω} :=
                    (measureReal_mono hsub_abs).trans (measureReal_union_le _ _)
              _ ≤ Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * ((sqNorm w).toNNReal : ℝ))) +
                  Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * ((sqNorm w).toNNReal : ℝ))) :=
                    add_le_add hpos_tail hneg_tail
              _ ≤ 2 * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := by linarith
          calc μ.real (⋃ i : Fin n, {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|})
              ≤ ∑ i : Fin n, μ.real {ω | (q : ℝ) / 2 ≤ |rowInner J w i ω|} :=
                measureReal_iUnion_fintype_le _
            _ ≤ ∑ _i : Fin n, 2 * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := Finset.sum_le_sum fun i _ => hrow i
            _ = 2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
        calc μ.real {ω | projModL2Norm J w q ω ≤ α * θ}
            ≤ μ.real E_lo + μ.real E_wrap := (measureReal_mono hcov).trans (measureReal_union_le _ _)
          _ ≤ (Real.exp (1 / 24 : ℝ) * (5 / 6 : ℝ)) ^ n +
              2 * (n : ℝ) * Real.exp (-(9 / 2 : ℝ) * (n : ℝ)) :=
                add_le_add (chi_integer_lower_tail hJ hw_ne) hwrap_prob
          _ ≤ κ := by linarith [hsched.2.2.2]

end Talon.Asymptotic
