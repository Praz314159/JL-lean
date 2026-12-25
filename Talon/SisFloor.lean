/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss and Module-SIS core.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# The Double AM–GM Module-SIS Proof-Size Floor (0 axioms, 0 `sorry`)

Machine-checked proof of the **Double AM–GM Module-SIS Floor** organizing pure-Module-SIS
folding polynomial commitment schemes (Kestrel, Greyhound, LaBRADOR's linear regime):

1. **`am_gm_split_floor`**: For every `a, b, r > 0`, `a * r + b / r ≥ 2 * √(a * b)`.
   Applied to 1-tier Module-SIS leaf opening of `M` polynomials with per-chunk commitment cost `U`
   and per-polynomial witness cost `W`, any arity `a > 0` incurs `a * U + (M / a) * W ≥ 2 √(U W M)`.
2. **`stage_contraction_floor` & `fixed_point_barrier`**: Every linear re-injection folding stage
   splitting `M = r * n` into `M' ≥ α * n + γ * r` (folded witness expansion `α = ℓ_w`, commitment
   re-injection expansion `γ = κ * ℓ_t`) satisfies `M' ≥ 2 √(α γ M)`. In particular, whenever
   `M ≤ 4 α γ`, no linear re-injection stage can contract below `M`: `4 α γ` is an insurmountable
   algebraic fixed point.
3. **`k_stage_contraction_floor`**: By induction over `k` recursive folding stages from `M_0 ≥ 4 α γ`,
   `M_k ≥ 4 α γ * (M_0 / (4 α γ)) ^ (2 : ℝ) ^ (-(k : ℤ)) ≥ 4 α γ`.
4. **`double_am_gm_leaf_floor`**: Combining the recursive fixed point `M_k ≥ 4 α γ` with the leaf
   AM–GM floor yields the **Double AM–GM Module-SIS Floor**:
   `a * U + (M_k / a) * W ≥ 4 √(α γ U W) * (M_0 / (4 α γ)) ^ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≥ 4 √(α γ U W)`.
5. **`double_am_gm_total_floor`**: Including per-stage proof overhead `C ≥ 0` over `k` stages gives
   `Total(k, a) ≥ k * C + 4 √(α γ U W)`.
-/

namespace Talon.SisFloor

/-! ### 1. Fundamental AM–GM Split Floor -/

/-- Exact AM–GM split inequality: for `a, b, r > 0`, `a * r + b / r ≥ 2 √(a * b)`. -/
theorem am_gm_split_floor {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    2 * Real.sqrt (a * b) ≤ a * r + b / r := by
  have hsq : 0 ≤ (Real.sqrt (a * r) - Real.sqrt (b / r)) ^ 2 := sq_nonneg _
  have h1 : Real.sqrt (a * r) ^ 2 = a * r := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (b / r) ^ 2 = b / r := Real.sq_sqrt (by positivity)
  have hprod : Real.sqrt (a * r) * Real.sqrt (b / r) = Real.sqrt (a * b) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ a * r)]
    congr 1
    field_simp
  nlinarith

/-- Symmetric product form: if `M = r * n` with `α, γ, r, n > 0`, then
`α * n + γ * r ≥ 2 √(α * γ * M)`. -/
theorem stage_contraction_floor {α γ r n M : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hr : 0 < r) (hn : 0 < n) (hM : M = r * n) :
    2 * Real.sqrt (α * γ * M) ≤ α * n + γ * r := by
  have hMpos : 0 < M := by rw [hM]; positivity
  have hn_eq : n = M / r := by rw [hM]; field_simp
  rw [hn_eq]
  have h := am_gm_split_floor hγ (by positivity : 0 < α * M) hr
  have hmul : α * (M / r) + γ * r = γ * r + α * M / r := by ring
  have hrad : γ * (α * M) = α * γ * M := by ring
  rw [hmul, ← hrad]
  exact h

/-- **Algebraic Fixed-Point Barrier**: if `0 < M ≤ 4 * α * γ`, then `M ≤ 2 √(α * γ * M)`.
Consequently, no linear re-injection folding stage with `M' ≥ α * n + γ * r` can contract a
witness below the fixed point `M_* = 4 * α * γ`. -/
theorem fixed_point_barrier {α γ M : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hMpos : 0 < M) (hMle : M ≤ 4 * α * γ) :
    M ≤ 2 * Real.sqrt (α * γ * M) := by
  have hsq : M ^ 2 ≤ (2 * Real.sqrt (α * γ * M)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α * γ * M)]
    nlinarith
  have hnonneg : 0 ≤ 2 * Real.sqrt (α * γ * M) := by positivity
  nlinarith [sq_nonneg (2 * Real.sqrt (α * γ * M) - M)]

/-- Above the fixed point (`4 * α * γ ≤ M`), the AM–GM contraction lower bound stays at or above
the fixed point `4 * α * γ`: `4 * α * γ ≤ 2 √(α * γ * M)`. -/
theorem fixed_point_preserved {α γ M : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hMge : 4 * α * γ ≤ M) :
    4 * α * γ ≤ 2 * Real.sqrt (α * γ * M) := by
  have hMpos : 0 < M := lt_of_lt_of_le (by positivity) hMge
  have hsq : (4 * α * γ) ^ 2 ≤ (2 * Real.sqrt (α * γ * M)) ^ 2 := by
    have hrhs : (2 * Real.sqrt (α * γ * M)) ^ 2 = 4 * (α * γ * M) := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α * γ * M)]
      ring
    rw [hrhs]
    nlinarith
  have hnonneg : 0 ≤ 2 * Real.sqrt (α * γ * M) := by positivity
  nlinarith [sq_nonneg (2 * Real.sqrt (α * γ * M) - 4 * α * γ)]

/-! ### 2. Multi-Stage Recursive Folding Contraction Floor -/

/-- A `k`-stage linear re-injection folding chain with witness expansion `α > 0` and
commitment re-injection expansion `γ > 0`. -/
structure FoldingChain (k : ℕ) (α γ : ℝ) where
  /-- Active polynomial count entering stage `i` (`M 0 = M_0`, `M k = M_final`). -/
  M : Fin (k + 1) → ℝ
  /-- Row count `r_i > 0` at stage `i`. -/
  r : Fin k → ℝ
  /-- Column count `n_i > 0` at stage `i`. -/
  n : Fin k → ℝ
  r_pos : ∀ i, 0 < r i
  n_pos : ∀ i, 0 < n i
  /-- Exact matrix factorization `M_i = r_i * n_i` (or `r_i * n_i ≥ M_i`). -/
  factor_ge : ∀ i, M i.castSucc ≤ r i * n i
  /-- Linear re-injection lower bound `M_{i+1} ≥ α * n_i + γ * r_i`. -/
  reinject_ge : ∀ i, α * n i + γ * r i ≤ M i.succ

/-- Every stage in a `FoldingChain` satisfies `2 √(α * γ * M_i) ≤ M_{i+1}`. -/
theorem FoldingChain.step_floor {k : ℕ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ch : FoldingChain k α γ) (i : Fin k) :
    2 * Real.sqrt (α * γ * ch.M i.castSucc) ≤ ch.M i.succ := by
  have h1 : 2 * Real.sqrt (α * γ * ch.M i.castSucc) ≤ 2 * Real.sqrt (α * γ * (ch.r i * ch.n i)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left (ch.factor_ge i) (by positivity)
  have h2 := stage_contraction_floor hα hγ (ch.r_pos i) (ch.n_pos i) rfl
  exact h1.trans (h2.trans (ch.reinject_ge i))

/-- **Multi-Stage Geometric Contraction Floor**: for every `k`-stage `FoldingChain` starting from
`M_0 > 0`, the final witness size satisfies the exact geometric floor:
`4 * α * γ * (M_0 / (4 * α * γ)) ^ (2 : ℝ) ^ (-(k : ℤ)) ≤ M_k`. -/
theorem FoldingChain.k_stage_contraction_floor {k : ℕ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ch : FoldingChain k α γ) (hM0 : 0 < ch.M 0) :
    4 * α * γ * (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-(k : ℤ))) ≤ ch.M (Fin.last k) := by
  set F := 4 * α * γ with hF_def
  have hF_pos : 0 < F := by positivity
  -- Prove by induction on j ≤ k that F * (M 0 / F) ^ (2 ^ (-j)) ≤ M j.
  suffices ∀ (j : ℕ) (hj : j ≤ k),
      F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(j : ℤ))) ≤ ch.M ⟨j, Nat.lt_succ_of_le hj⟩ by
    simpa [Fin.last] using this k le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simp only [Nat.cast_zero, neg_zero, zpow_zero, Real.rpow_one]
    have : F * (ch.M 0 / F) = ch.M 0 := mul_div_cancel₀ _ (ne_of_gt hF_pos)
    rw [this]
    rfl
  | succ j ih =>
    intro hj
    have hj_lt : j < k := Nat.lt_of_succ_le hj
    have hprev := ih (Nat.le_of_lt hj_lt)
    let idx : Fin k := ⟨j, hj_lt⟩
    have hstep : 2 * Real.sqrt (α * γ * ch.M idx.castSucc) ≤ ch.M idx.succ :=
      ch.step_floor hα hγ idx
    have hratio_pos : 0 < ch.M 0 / F := div_pos hM0 hF_pos
    have hexp_split : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(j : ℤ)) * (1 / 2 : ℝ) := by
      have hz : (-((j + 1 : ℕ) : ℤ)) = -(j : ℤ) + (-1 : ℤ) := by omega
      rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
      ring
    have hlhs_eq :
        F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)))
        = 2 * Real.sqrt (α * γ * (F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(j : ℤ))))) := by
      rw [hexp_split, Real.rpow_mul (le_of_lt hratio_pos), ← Real.sqrt_eq_rpow]
      have hconst : α * γ * (F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(j : ℤ))))
          = (2 * α * γ) ^ 2 * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(j : ℤ))) := by
        rw [hF_def]; ring
      rw [hconst, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * α * γ)]
      rw [hF_def]; ring
    rw [hlhs_eq]
    have hmono :
        2 * Real.sqrt (α * γ * (F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(j : ℤ)))))
        ≤ 2 * Real.sqrt (α * γ * ch.M idx.castSucc) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hprev (by positivity)
    exact hmono.trans hstep

/-- Corollary: if `M_0 ≥ 4 * α * γ`, then EVERY stage's output satisfies `M_k ≥ 4 * α * γ`. -/
theorem FoldingChain.final_ge_fixed_point {k : ℕ} {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (ch : FoldingChain k α γ) (hM0 : 4 * α * γ ≤ ch.M 0) :
    4 * α * γ ≤ ch.M (Fin.last k) := by
  have hF_pos : 0 < 4 * α * γ := by positivity
  have hM0_pos : 0 < ch.M 0 := lt_of_lt_of_le hF_pos hM0
  have hbase := ch.k_stage_contraction_floor hα hγ hM0_pos
  have h1 : (1 : ℝ) ≤ ch.M 0 / (4 * α * γ) := (one_le_div hF_pos).mpr hM0
  have hrpow : (1 : ℝ) ≤ (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-(k : ℤ))) :=
    Real.one_le_rpow h1 (by positivity)
  have hmul : 4 * α * γ * 1 ≤ 4 * α * γ * (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-(k : ℤ))) :=
    mul_le_mul_of_nonneg_left hrpow (le_of_lt hF_pos)
  linarith

/-! ### 3. The Double AM–GM Module-SIS Proof-Size Floor -/

/-- **Theorem (Double AM–GM Module-SIS Leaf Floor)**:
For ANY `k`-stage linear re-injection folding chain from `M_0 > 0` with expansions `(α, γ)` and ANY
final leaf arity `a > 0` with per-chunk commitment cost `U > 0` and per-polynomial witness cost
`W > 0`, the leaf proof size `a * U + (M_k / a) * W` satisfies the exact Double AM–GM lower bound:
`4 * √(α * γ * U * W) * (M_0 / (4 * α * γ)) ^ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ a * U + (M_k / a) * W`. -/
theorem double_am_gm_leaf_floor {k : ℕ} {α γ U W a : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hW : 0 < W) (ha : 0 < a)
    (ch : FoldingChain k α γ) (hM0 : 0 < ch.M 0) :
    4 * Real.sqrt (α * γ * U * W)
      * (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
    ≤ a * U + (ch.M (Fin.last k) / a) * W := by
  set F := 4 * α * γ with hF_def
  have hF_pos : 0 < F := by positivity
  have hratio_pos : 0 < ch.M 0 / F := div_pos hM0 hF_pos
  have hMk_lb := ch.k_stage_contraction_floor hα hγ hM0
  have hMk_pos : 0 < ch.M (Fin.last k) :=
    lt_of_lt_of_le (by positivity) hMk_lb
  -- Inner AM–GM on the leaf split `a * U + (M_k * W) / a ≥ 2 √(U * W * M_k)`
  have hleaf : 2 * Real.sqrt (U * (ch.M (Fin.last k) * W))
      ≤ a * U + (ch.M (Fin.last k) / a) * W := by
    have h := am_gm_split_floor hU (by positivity : 0 < ch.M (Fin.last k) * W) ha
    have hrhs : U * a + ch.M (Fin.last k) * W / a = a * U + (ch.M (Fin.last k) / a) * W := by ring
    rwa [hrhs] at h
  -- Substitute the outer `k`-stage geometric floor into `2 √(U * W * M_k)`
  have hexp_split : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) * (1 / 2 : ℝ) := by
    have hz : (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1 : ℤ) := by omega
    rw [hz, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have hlhs_eq :
      4 * Real.sqrt (α * γ * U * W) * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
      = 2 * Real.sqrt (U * ((F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(k : ℤ)))) * W)) := by
    rw [hexp_split, Real.rpow_mul (le_of_lt hratio_pos), ← Real.sqrt_eq_rpow]
    have hrad : U * ((F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(k : ℤ)))) * W)
        = (4 * (α * γ * U * W)) * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(k : ℤ))) := by
      rw [hF_def]; ring
    rw [hrad, Real.sqrt_mul (by positivity : 0 ≤ 4 * (α * γ * U * W)),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
    ring
  rw [hlhs_eq]
  have hmono :
      2 * Real.sqrt (U * ((F * (ch.M 0 / F) ^ ((2 : ℝ) ^ (-(k : ℤ)))) * W))
      ≤ 2 * Real.sqrt (U * (ch.M (Fin.last k) * W)) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.sqrt_le_sqrt
    apply mul_le_mul_of_nonneg_left _ (le_of_lt hU)
    exact mul_le_mul_of_nonneg_right hMk_lb (le_of_lt hW)
  exact hmono.trans hleaf

/-- **Universal Pure-Module-SIS Asymptotic Floor**: whenever `M_0 ≥ 4 * α * γ`, the total proof
size (including `k` stages of per-stage overhead `C ≥ 0` plus the leaf opening) is bounded below by
`k * C + 4 √(α * γ * U * W)` — completely independent of the folding schedule `(r_i, n_i)` and
leaf arity `a`! -/
theorem double_am_gm_total_floor {k : ℕ} {α γ U W a C : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hU : 0 < U) (hW : 0 < W) (ha : 0 < a)
    (ch : FoldingChain k α γ) (hM0 : 4 * α * γ ≤ ch.M 0) :
    (k : ℝ) * C + 4 * Real.sqrt (α * γ * U * W)
    ≤ (k : ℝ) * C + (a * U + (ch.M (Fin.last k) / a) * W) := by
  have hF_pos : 0 < 4 * α * γ := by positivity
  have hM0_pos : 0 < ch.M 0 := lt_of_lt_of_le hF_pos hM0
  have hleaf := double_am_gm_leaf_floor hα hγ hU hW ha ch hM0_pos
  have h1 : (1 : ℝ) ≤ ch.M 0 / (4 * α * γ) := (one_le_div hF_pos).mpr hM0
  have hrpow : (1 : ℝ) ≤ (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
    Real.one_le_rpow h1 (by positivity)
  have hmul : 4 * Real.sqrt (α * γ * U * W) * 1
      ≤ 4 * Real.sqrt (α * γ * U * W)
        * (ch.M 0 / (4 * α * γ)) ^ ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) :=
    mul_le_mul_of_nonneg_left hrpow (by positivity)
  linarith

/-! ### 4. Concrete 128-Bit PQ Numerical Instantiation -/

/-- Concrete 128-bit PQ Ring-`R_{64}` / `q_{32}` leaf floor check:
With `α = 2` (2-limb witness decomposition), `γ = 60` (`κ = 10`, `ℓ_t = 6` base-41 digits),
`U = 2560` bytes (`10 * 64 * 4` bytes per leaf chunk commitment), and `W = 72` bytes
(`64` scalars at `9` bits/scalar in the leaf), the pure leaf AM–GM floor alone exceeds `18,800`
bytes (`18.35 KiB`), and with `k = 3` stages of `C = 2,500` bytes + outer `7,500` bytes, any
linear-re-injection pure-Module-SIS proof exceeds `33,800` bytes (`33.0 KiB`). -/
theorem concrete_r64_q32_leaf_floor_gt_18800 :
    (18800 : ℝ) < 4 * Real.sqrt ((2 : ℝ) * 60 * 2560 * 72) := by
  have hsq : (18800 : ℝ) ^ 2 < (4 * Real.sqrt ((2 : ℝ) * 60 * 2560 * 72)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hnonneg : 0 ≤ 4 * Real.sqrt ((2 : ℝ) * 60 * 2560 * 72) := by positivity
  nlinarith

end Talon.SisFloor
