/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.MeanInequalities

/-!
# The comb reduction — extremal reduction for Fourier small-ball bounds (PROVED)

The mixed-witness → all-equal-witness ("comb") reduction behind the Fourier-analytic per-row
small-ball bound. This is the CLT-free route to per-row anti-concentration over `ℤ/qℤ`: it is
*sparse-aware* (valid for witnesses with any number of nonzero coordinates), which is exactly what
the Gaussian-heuristic route gets wrong — the heuristic per-row bound is falsified by sparse
borderline witnesses (e.g. two equal coordinates give per-row probability `7/8`, not `≈ 1/√2`;
this breaks the ℓ∞ modular JL lemma of Orthus, Theorem 6, as stated there).

Background. Over `ℤ/qℤ` the characteristic function of a χ-weighted sum `S = ∑ⱼ χⱼ·vⱼ` at
frequency `k` is the **nonnegative** product `∏ⱼ cos²(π k vⱼ/q)`. Majorizing the indicator of an
arc by a nonnegative-spectrum kernel `g` (Fejér) bounds `Pr[S + a ∈ arc]`, uniformly in the shift
`a`, by `(1/q)·∑ₖ ĝ(k)·∏ⱼ cos²(π k vⱼ/q)`. The lemmas in this file bound that functional by its
value at an **all-equal ("comb") witness**: weighted AM–GM with the norm weights `θⱼ = wⱼ/∑w`
(`wⱼ = vⱼ²`) decouples the product,

  `∏ⱼ xⱼ ≤ ∑ⱼ θⱼ · xⱼ^(1/θⱼ)`,

so the arbitrary-witness functional is at most `max_u ∑ₖ ĝ(k)·[cos²(π k u/q)]^(N²/u²)` whenever
`∑ vⱼ² ≥ N²` and `0 < |vⱼ| ≤ m`. Weighted AM–GM is an equality on the all-equal family, so the
reduction is tight exactly on the extremal configurations — a discrete analogue of the
Erdős–Littlewood–Offord "equal coefficients concentrate most" phenomenon, transplanted to `ℤ/qℤ`.

Everything here is **finite real analysis** — finite sums, `Real.rpow`, cosines; no probability
and no measure theory. The probabilistic interface (characteristic-function product formula for
`IsChiEntry` rows and the Fejér majorant on `ℤ/qℤ`) is layered on separately.
-/

open Finset

namespace Talon.Analytic

/-- **Weighted AM–GM decoupling with norm weights.** For nonnegative factors `x j` and positive
weights `w j` (total `W = ∑ w`), the product is dominated by the `w`-weighted average of the
per-factor powers `x j ^ (W / w j)`. Equality holds when all `x j ^ (W / w j)` coincide — in
particular on all-equal configurations, which is why the comb reduction is tight there. -/
theorem prod_le_weightedSum_rpow {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {x w : ι → ℝ} (hx : ∀ j ∈ s, 0 ≤ x j) (hw : ∀ j ∈ s, 0 < w j) :
    ∏ j ∈ s, x j ≤
      ∑ j ∈ s, (w j / ∑ i ∈ s, w i) * x j ^ ((∑ i ∈ s, w i) / w j) := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  have key := Real.geom_mean_le_arith_mean_weighted s
    (fun j => w j / ∑ i ∈ s, w i) (fun j => x j ^ ((∑ i ∈ s, w i) / w j))
    (fun j hj => div_nonneg (hw j hj).le hW.le)
    (by rw [← Finset.sum_div, div_self hW.ne'])
    (fun j hj => Real.rpow_nonneg (hx j hj) _)
  refine le_trans (le_of_eq (Finset.prod_congr rfl fun j hj => ?_)) key
  have hwj : w j ≠ 0 := (hw j hj).ne'
  have hWne : (∑ i ∈ s, w i) ≠ 0 := hW.ne'
  have he : (∑ i ∈ s, w i) / w j * (w j / ∑ i ∈ s, w i) = 1 := by
    field_simp
  rw [← Real.rpow_mul (hx j hj), he, Real.rpow_one]

/-- A convex combination is at most the maximum of its entries. -/
theorem weightedSum_le_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {θ y : ι → ℝ} (hθ : ∀ j ∈ s, 0 ≤ θ j) (hθ1 : ∑ j ∈ s, θ j = 1) :
    ∑ j ∈ s, θ j * y j ≤ s.sup' hs y :=
  calc ∑ j ∈ s, θ j * y j
      ≤ ∑ j ∈ s, θ j * s.sup' hs y :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (Finset.le_sup' y hj) (hθ j hj)
    _ = s.sup' hs y := by rw [← Finset.sum_mul, hθ1, one_mul]

/-- **The comb reduction.** For nonnegative frequency weights `g` and nonnegative factors
`x k j`, the `g`-weighted sum of the products over `j` is at most the same functional evaluated
with a SINGLE factor raised to the norm-weighted exponent `(∑ w) / w j`, maximized over `j`.
(In the application: `x k j = cos²(c k · v j)`, `w j = v j²` — an arbitrary witness is dominated
by the worst all-equal comb.) -/
theorem sum_mul_prod_le_sup'_comb {ι K : Type*} {s : Finset ι} (hs : s.Nonempty) {t : Finset K}
    {g : K → ℝ} (hg : ∀ k ∈ t, 0 ≤ g k)
    {x : K → ι → ℝ} (hx : ∀ k ∈ t, ∀ j ∈ s, 0 ≤ x k j)
    {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j) :
    ∑ k ∈ t, g k * ∏ j ∈ s, x k j ≤
      s.sup' hs fun j => ∑ k ∈ t, g k * x k j ^ ((∑ i ∈ s, w i) / w j) := by
  have hW : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw hs
  calc ∑ k ∈ t, g k * ∏ j ∈ s, x k j
      ≤ ∑ k ∈ t, g k *
          ∑ j ∈ s, (w j / ∑ i ∈ s, w i) * x k j ^ ((∑ i ∈ s, w i) / w j) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (prod_le_weightedSum_rpow hs (hx k hk) hw) (hg k hk)
    _ = ∑ j ∈ s, (w j / ∑ i ∈ s, w i) *
          ∑ k ∈ t, g k * x k j ^ ((∑ i ∈ s, w i) / w j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := weightedSum_le_sup' hs (fun j hj => div_nonneg (hw j hj).le hW.le)
        (by rw [← Finset.sum_div, div_self hW.ne'])

/-- Exponent lowering on `[0,1]`: for a base in `[0,1]`, lowering a positive real exponent can
only increase the power. (The `x = 0` case is by `0^a = 0`.) -/
theorem rpow_le_rpow_exponent_le {x a b : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hb : 0 < b) (hba : b ≤ a) : x ^ a ≤ x ^ b := by
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow (hb.trans_le hba).ne', Real.zero_rpow hb.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h0 hx1 hba

/-- **Comb reduction with a norm floor.** If moreover each factor is `≤ 1` and the total weight
is at least `N² > 0`, the exponent can be fixed at `N² / w j`, independent of the actual total —
this is what lets a single one-parameter family of comb bounds cover every witness with
`∑ w ≥ N²`. -/
theorem sum_mul_prod_le_sup'_comb_of_le {ι K : Type*} {s : Finset ι} (hs : s.Nonempty)
    {t : Finset K} {g : K → ℝ} (hg : ∀ k ∈ t, 0 ≤ g k)
    {x : K → ι → ℝ} (hx0 : ∀ k ∈ t, ∀ j ∈ s, 0 ≤ x k j)
    (hx1 : ∀ k ∈ t, ∀ j ∈ s, x k j ≤ 1)
    {w : ι → ℝ} (hw : ∀ j ∈ s, 0 < w j)
    {N2 : ℝ} (hN : 0 < N2) (hNW : N2 ≤ ∑ i ∈ s, w i) :
    ∑ k ∈ t, g k * ∏ j ∈ s, x k j ≤
      s.sup' hs fun j => ∑ k ∈ t, g k * x k j ^ (N2 / w j) := by
  refine (sum_mul_prod_le_sup'_comb hs hg hx0 hw).trans
    (Finset.sup'_le hs _ fun j hj => ?_)
  have hwj := hw j hj
  have step : (∑ k ∈ t, g k * x k j ^ ((∑ i ∈ s, w i) / w j)) ≤
      ∑ k ∈ t, g k * x k j ^ (N2 / w j) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (rpow_le_rpow_exponent_le (hx0 k hk j hj) (hx1 k hk j hj)
        (div_pos hN hwj) (by gcongr)) (hg k hk)
  exact step.trans (Finset.le_sup' (fun j => ∑ k ∈ t, g k * x k j ^ (N2 / w j)) hj)

/-- **Cosine comb reduction** — the form used for the mod-`q` small ball. For any real
frequencies `c k`, nonnegative frequency weights `g k`, and an integer witness `v` with
`0 < |v j| ≤ m` on its support `s` and `∑ (v j)² ≥ N² > 0`, the witness's cosine-product
functional is dominated by the worst **all-equal comb** over magnitudes `u ∈ [1, m]`:

  `∑ₖ g k · ∏ⱼ cos²(c k · v j) ≤ max_{1 ≤ u ≤ m} ∑ₖ g k · (cos²(c k · u))^(N²/u²)`.

In the application `c k = π k / q` and `g` is the Fejér kernel, so the left side dominates the
sup-over-shifts arc probability of `∑ⱼ χⱼ vⱼ mod q` and the right side is a computable
one-parameter family (the exact worst-case witnesses are the all-equal ones, on which the
underlying AM–GM is an equality). -/
theorem sum_mul_prod_cos_sq_le {ι K : Type*} {s : Finset ι} (hs : s.Nonempty) {t : Finset K}
    {g : K → ℝ} (hg : ∀ k ∈ t, 0 ≤ g k) (c : K → ℝ) {v : ι → ℤ} {m : ℕ}
    (hIcc : (Finset.Icc (1 : ℤ) (m : ℤ)).Nonempty)
    (hv0 : ∀ j ∈ s, v j ≠ 0) (hvm : ∀ j ∈ s, |v j| ≤ (m : ℤ))
    {N2 : ℝ} (hN : 0 < N2) (hNW : N2 ≤ ∑ j ∈ s, (v j : ℝ) ^ 2) :
    ∑ k ∈ t, g k * ∏ j ∈ s, Real.cos (c k * (v j : ℝ)) ^ 2 ≤
      (Finset.Icc (1 : ℤ) (m : ℤ)).sup' hIcc fun u =>
        ∑ k ∈ t, g k * (Real.cos (c k * (u : ℝ)) ^ 2) ^ (N2 / (u : ℝ) ^ 2) := by
  have hw : ∀ j ∈ s, (0 : ℝ) < (v j : ℝ) ^ 2 := fun j hj => by
    have hne : ((v j : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (hv0 j hj)
    positivity
  have base := sum_mul_prod_le_sup'_comb_of_le hs hg
    (x := fun k j => Real.cos (c k * (v j : ℝ)) ^ 2)
    (fun k _ j _ => sq_nonneg _) (fun k _ j _ => Real.cos_sq_le_one _)
    hw hN hNW
  refine base.trans (Finset.sup'_le hs _ fun j hj => ?_)
  have hmem : |v j| ∈ Finset.Icc (1 : ℤ) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨Int.one_le_abs (hv0 j hj), hvm j hj⟩
  have habs : ((|v j| : ℤ) : ℝ) = |(v j : ℝ)| := Int.cast_abs
  have hcos : ∀ k, Real.cos (c k * (v j : ℝ)) ^ 2
      = Real.cos (c k * ((|v j| : ℤ) : ℝ)) ^ 2 := fun k => by
    rw [habs]
    rcases abs_choice ((v j : ℝ)) with hc | hc
    · rw [hc]
    · rw [hc, mul_neg, Real.cos_neg]
  have hsq : (((|v j| : ℤ) : ℝ)) ^ 2 = (v j : ℝ) ^ 2 := by
    rw [habs, sq_abs]
  calc (∑ k ∈ t, g k * (Real.cos (c k * (v j : ℝ)) ^ 2) ^ (N2 / (v j : ℝ) ^ 2))
      = ∑ k ∈ t, g k *
          (Real.cos (c k * ((|v j| : ℤ) : ℝ)) ^ 2) ^ (N2 / ((|v j| : ℤ) : ℝ) ^ 2) :=
        Finset.sum_congr rfl fun k _ => by rw [hcos k, ← hsq]
    _ ≤ _ := Finset.le_sup'
        (fun u : ℤ => ∑ k ∈ t, g k * (Real.cos (c k * (u : ℝ)) ^ 2) ^ (N2 / (u : ℝ) ^ 2)) hmem

end Talon.Analytic
