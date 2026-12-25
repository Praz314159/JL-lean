/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.MeasureTheory.Integral.Prod
import Talon.KaneNelsonUpperTail

/-!
# 4-Step Structured Kane–Nelson Projection (0 axioms, 0 `sorry`)

Formalizes the algebraic and probabilistic foundations of the **4-Step Structured Kane–Nelson
Projection** (`StructuredKaneNelson` in Cerberus PCS & Peregrine Falcon-512 aggregator):

Given an input vector `x` factored into `L = 4` stages (`N = J₀ · J₁ · J₂ · J₃`), each stage `t`
applies a shared block-sparse Kane–Nelson matrix `Ψₜ ∈ {-1, 0, +1}^{(sₜ · Bₜ) × mₜ}` in parallel
across `Mₜ` contiguous blocks: `x ↦ (I_{Mₜ} ⊗ Ψₜ) x`.

## Proved Theorems (all 0 axioms, 0 `sorry`)

1. **Exact Adjoint & Sublinear Verifier Contraction (`knStage_adjoint`, `knStage_verifier_contraction`):**
   * `⟨λ, (I_M ⊗ Ψ) v⟩ = ⟨(I_M ⊗ Ψᵀ) λ, v⟩`
   * For any Kronecker-factored multilinear table `eq_hi(k) · eq_lo(j)`,
     `∑_{k,j} ((I_M ⊗ Ψᵀ) λ)_{k,j} · eq_hi(k) · eq_lo(j) = ∑_{k,b,r} λ_{k,b,r} · eq_hi(k) · (Ψ eq_lo)_{b,r}`,
     proving exact correctness of the `O(∑ sₜ c_mid Jₜ)` bottom-up verifier contraction.
2. **Exact Parallel-Block Stage Mean & Variance (`IsKNMatrix.stageEnergy_integral`,
   `IsKNMatrix.stageEnergy_variance_le`):**
   * Even when all `M` parallel blocks share the **same** Kane–Nelson matrix `Ψ`:
     * `E[‖(I_M ⊗ Ψ) X‖₂²] = s · ‖X‖₂²`
     * `Var(‖(I_M ⊗ Ψ) X‖₂²) ≤ (2 s / B) · ‖X‖₂⁴` (relative variance `≤ 2 / (s · B)`, independent of `M` and `m`!).
3. **Exact Multi-Stage Product-Measure Composition (`prod_energy_integral`, `fourStage_energy_integral`,
   `prod_lower_tail_le`, `prod_upper_tail_le`, `fourStage_two_sided_tail_le`):**
   * For 4 independent stages `(s₀, s₁, s₂, s₃)`:
     `E[‖Π₄(x)‖₂²] = (s₀ · s₁ · s₂ · s₃) · ‖x‖₂²`.
   * For Cerberus/Peregrine parameters `(4, 4, 4, 16)`: exact variance multiplier is `1024`,
     with per-stage relative variance `≤ 1/16` (stages `0..2`, `c_mid = 32`) and `≤ 1/80` (stage `3`, `n_out = 160`).
   * Conditional Tonelli union bound composes per-stage lower and upper tails across 4 independent
     stages cleanly, instantiated with `knMatrix_two_sided_1024` for a concrete 0-axiom 126-bit
     4-stage two-sided norm-preservation bound (`fourStage_kn_1024_two_sided`).
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Talon.StructuredKaneNelson

open Talon.KaneNelson

/-! ### 1. Deterministic Block-Tensor Stage Operator, Adjoint, and Verifier Contraction -/

/-- Deterministic application of a single Kane–Nelson block `(h, σ)` to a real vector `v : Fin m → ℝ`. -/
def detBlockCoord {B m : ℕ} (h : Fin m → Fin B) (σ : Fin m → ℤ)
    (v : Fin m → ℝ) (r : Fin B) : ℝ :=
  ∑ j : Fin m, if h j = r then (σ j : ℝ) * v j else 0

/-- Deterministic stage output `(I_M ⊗ Ψ) v` indexed by block `k : Fin M`, KN-block `b : Fin s`,
and row `r : Fin B`. -/
def detStageCoord {M s B m : ℕ} (h : Fin s → Fin m → Fin B) (σ : Fin s → Fin m → ℤ)
    (v : Fin M → Fin m → ℝ) (k : Fin M) (b : Fin s) (r : Fin B) : ℝ :=
  detBlockCoord (h b) (σ b) (v k) r

/-- Deterministic stage transpose `(I_M ⊗ Ψᵀ) lam` indexed by `(k : Fin M, j : Fin m)`. -/
def detStageTranspose {M s B m : ℕ} (h : Fin s → Fin m → Fin B) (σ : Fin s → Fin m → ℤ)
    (lam : Fin M → Fin s → Fin B → ℝ) (k : Fin M) (j : Fin m) : ℝ :=
  ∑ b : Fin s, (σ b j : ℝ) * lam k b (h b j)

/-- **Exact Adjoint Identity:** `⟨λ, (I_M ⊗ Ψ) v⟩ = ⟨(I_M ⊗ Ψᵀ) λ, v⟩`. -/
theorem knStage_adjoint {M s B m : ℕ} (h : Fin s → Fin m → Fin B) (σ : Fin s → Fin m → ℤ)
    (v : Fin M → Fin m → ℝ) (lam : Fin M → Fin s → Fin B → ℝ) :
    (∑ k : Fin M, ∑ b : Fin s, ∑ r : Fin B, lam k b r * detStageCoord h σ v k b r) =
      ∑ k : Fin M, ∑ j : Fin m, detStageTranspose h σ lam k j * v k j := by
  refine Finset.sum_congr rfl fun k _ => ?_
  calc ∑ b : Fin s, ∑ r : Fin B, lam k b r * detStageCoord h σ v k b r
      = ∑ b : Fin s, ∑ r : Fin B, ∑ j : Fin m,
          if h b j = r then lam k b r * ((σ b j : ℝ) * v k j) else 0 := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ => ?_
        simp only [detStageCoord, detBlockCoord, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
    _ = ∑ b : Fin s, ∑ j : Fin m, ∑ r : Fin B,
          if h b j = r then lam k b r * ((σ b j : ℝ) * v k j) else 0 := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ b : Fin s, ∑ j : Fin m, (σ b j : ℝ) * lam k b (h b j) * v k j := by
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_ite_eq Finset.univ (h b j) (fun r => lam k b r * ((σ b j : ℝ) * v k j))]
        simp only [Finset.mem_univ, ↓reduceIte]
        ring
    _ = ∑ j : Fin m, ∑ b : Fin s, (σ b j : ℝ) * lam k b (h b j) * v k j := Finset.sum_comm
    _ = ∑ j : Fin m, detStageTranspose h σ lam k j * v k j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [detStageTranspose, Finset.sum_mul]

/-- **Exact Bottom-Up Verifier Contraction Identity:**
Evaluating the multilinear extension of `(I_M ⊗ Ψᵀ) λ` against a factored equality table
`eq_hi(k) · eq_lo(j)` reduces identically to applying `Ψ` once to `eq_lo` (independent of `M`!). -/
theorem knStage_verifier_contraction {M s B m : ℕ}
    (h : Fin s → Fin m → Fin B) (σ : Fin s → Fin m → ℤ)
    (lam : Fin M → Fin s → Fin B → ℝ) (eq_hi : Fin M → ℝ) (eq_lo : Fin m → ℝ) :
    (∑ k : Fin M, ∑ j : Fin m, detStageTranspose h σ lam k j * (eq_hi k * eq_lo j)) =
      ∑ k : Fin M, ∑ b : Fin s, ∑ r : Fin B,
        lam k b r * (eq_hi k * detBlockCoord (h b) (σ b) eq_lo r) := by
  have hadj := knStage_adjoint h σ (fun k j => eq_hi k * eq_lo j) lam
  rw [← hadj]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [detStageCoord, detBlockCoord, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### 2. Parallel-Block Stage Energy, Exact Mean, and Shared-Matrix Variance -/

/-- Total squared ℓ₂ energy of `(I_M ⊗ Ψ) X` across `M` parallel blocks `X : Fin M → Fin m → ℝ`. -/
def knStageEnergy {Ω : Type*} {M s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ)
    (X : Fin M → Fin m → ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin M, ∑ b : Fin s, knBlockEnergy (h b) (σ b) (X k) ω

/-- Total squared ℓ₂ norm `‖X‖_F² = ∑ k, ∑ j, X k j ^ 2`. -/
def matSqNorm {M m : ℕ} (X : Fin M → Fin m → ℝ) : ℝ :=
  ∑ k : Fin M, ∑ j : Fin m, (X k j) ^ 2

theorem knStageEnergy_nonneg {Ω : Type*} {M s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ)
    (X : Fin M → Fin m → ℝ) (ω : Ω) :
    0 ≤ knStageEnergy h σ X ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matSqNorm_nonneg {M m : ℕ} (X : Fin M → Fin m → ℝ) :
    0 ≤ matSqNorm X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Measurability of `knBlockEnergy` (structural composition, instant elaboration). -/
theorem measurable_knBlockEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    Measurable (knBlockEnergy h σ w) := by
  unfold knBlockEnergy knBlockCoordR
  refine Finset.measurable_sum Finset.univ fun r _ => (Finset.measurable_sum Finset.univ fun j _ => ?_).pow_const 2
  exact Measurable.ite
    (measurableSet_eq_fun (hB.hash_unif j).measurable measurable_const)
    ((Measurable.of_discrete.comp (hB.sign_rad j).measurable).mul_const (w j))
    measurable_const

/-- Integrability of `knBlockEnergy` (bounded a.e. by `B · (∑ |wⱼ|)²`). -/
theorem integrable_knBlockEnergy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    Integrable (knBlockEnergy h σ w) μ := by
  let U : ℝ := ∑ j : Fin m, |w j|
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ j ω : ℝ)| = 1 := by
    rw [ae_all_iff]
    intro j
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  refine Integrable.mono' (integrable_const ((B : ℝ) * U ^ 2))
    (measurable_knBlockEnergy hB w).aestronglyMeasurable ?_
  filter_upwards [hall] with ω hω
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  unfold knBlockEnergy knBlockCoordR
  have hcoord : ∀ r : Fin B,
      (∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0) ^ 2 ≤ U ^ 2 := by
    intro r
    have habs : |∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0| ≤ U := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      by_cases hhr : h j ω = r
      · simp only [hhr, ↓reduceIte, abs_mul, hω j, one_mul, le_refl]
      · simp [hhr]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  calc ∑ r : Fin B, (∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0) ^ 2
      ≤ ∑ _r : Fin B, U ^ 2 := Finset.sum_le_sum fun r _ => hcoord r
    _ = (B : ℝ) * U ^ 2 := by simp

/-- **Exact Stage 1st Moment (Variance Multiplier `s`):**
Applying a shared `s`-block Kane–Nelson matrix `Ψ` across `M` parallel blocks satisfies
`E[‖(I_M ⊗ Ψ) X‖₂²] = s · ‖X‖_F²` for every `M`, `m`, and `X`. -/
theorem stageEnergy_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M s B m : ℕ}
    {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (X : Fin M → Fin m → ℝ) :
    ∫ ω, knStageEnergy h σ X ω ∂μ = (s : ℝ) * matSqNorm X := by
  unfold knStageEnergy matSqNorm
  rw [integral_finsetSum _ fun k _ =>
    integrable_finsetSum _ fun b _ => integrable_knBlockEnergy (hM.block b) (X k)]
  have hinner : ∀ k : Fin M,
      ∫ ω, ∑ b : Fin s, knBlockEnergy (h b) (σ b) (X k) ω ∂μ =
        (s : ℝ) * ∑ j : Fin m, (X k j) ^ 2 := by
    intro k
    rw [integral_finsetSum _ fun b _ => integrable_knBlockEnergy (hM.block b) (X k)]
    simp_rw [(hM.block _).knBlockEnergy_integral (X k), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]

/-- Helper: two edges in `upperPairs m` have all even vertex degrees iff they are equal. -/
private theorem even_edgeDeg_two_iff' {m : ℕ} {e₁ e₂ : Fin m × Fin m}
    (he₁ : e₁ ∈ upperPairs m) (he₂ : e₂ ∈ upperPairs m) :
    (∀ v : Fin m, Even (edgeDeg ![e₁, e₂] v)) ↔ e₁ = e₂ := by
  have hlt1 := mem_upperPairs.mp he₁
  have hlt2 := mem_upperPairs.mp he₂
  constructor
  · intro hall
    have h1 := hall e₁.1
    have h2 := hall e₁.2
    simp only [edgeDeg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, pairDeg] at h1 h2
    have hne1 : e₁.2 ≠ e₁.1 := hlt1.ne'
    have hne2 : e₁.1 ≠ e₁.2 := hlt1.ne
    simp only [↓reduceIte, hne1, hne2] at h1 h2
    have he1_hit : e₂.1 = e₁.1 ∨ e₂.2 = e₁.1 := by
      by_contra hnot; push Not at hnot
      simp only [hnot.1, hnot.2, ↓reduceIte] at h1
      norm_num at h1
    have he2_hit : e₂.1 = e₁.2 ∨ e₂.2 = e₁.2 := by
      by_contra hnot; push Not at hnot
      simp only [hnot.1, hnot.2, ↓reduceIte] at h2
      norm_num at h2
    ext <;> rcases he1_hit with ha | ha <;> rcases he2_hit with hb | hb <;> omega
  · rintro rfl v
    simp only [edgeDeg, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨pairDeg e₁ v, by omega⟩

/-- Integrability of a bounded product of `knDelta` terms (structural measurability). -/
private theorem integrable_pairTerm2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (e₁ e₂ : Fin m × Fin m) (c : ℝ) :
    Integrable (fun ω => c * ∏ t : Fin 2, hashInd h (![e₁, e₂] t) ω * signPair σ (![e₁, e₂] t) ω) μ := by
  have hm : Measurable (fun ω => c * ∏ t : Fin 2, hashInd h (![e₁, e₂] t) ω * signPair σ (![e₁, e₂] t) ω) := by
    refine measurable_const.mul (Finset.measurable_prod Finset.univ fun t _ => ?_)
    have mh : Measurable (hashInd h (![e₁, e₂] t)) :=
      Measurable.ite (measurableSet_eq_fun (hB.hash_unif (![e₁, e₂] t).1).measurable
        (hB.hash_unif (![e₁, e₂] t).2).measurable) measurable_const measurable_const
    have ms : Measurable (signPair σ (![e₁, e₂] t)) :=
      (Measurable.of_discrete.comp (hB.sign_rad (![e₁, e₂] t).1).measurable).mul
        (Measurable.of_discrete.comp (hB.sign_rad (![e₁, e₂] t).2).measurable)
    exact mh.mul ms
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ j ω : ℝ)| = 1 := by
    rw [ae_all_iff]; intro j
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  refine Integrable.mono' (integrable_const |c|) hm.aestronglyMeasurable ?_
  filter_upwards [hall] with ω hω
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hle : (∏ t : Fin 2, |hashInd h (![e₁, e₂] t) ω * signPair σ (![e₁, e₂] t) ω|) ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun t _ => ?_
    rw [abs_mul]
    have hh : |hashInd h (![e₁, e₂] t) ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
    have hs : |signPair σ (![e₁, e₂] t) ω| = 1 := by
      simp only [signPair, abs_mul, hω (![e₁, e₂] t).1, hω (![e₁, e₂] t).2, mul_one]
    rw [hs, mul_one]; exact hh
  exact mul_le_of_le_one_right (abs_nonneg c) hle

/-- **Exact Cross-Block Covariance of a Shared Kane–Nelson Block:**
For any two vectors `u, v : Fin m → ℝ` projected by the **same** Kane–Nelson block `(h, σ)`:
`E[Δ(u) · Δ(v)] = (2 / B) · ((∑ j, u j * v j)² - ∑ j, u j ^ 2 * v j ^ 2)`. -/
theorem knDelta_mul_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B)
    {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u v : Fin m → ℝ) :
    ∫ ω, knDelta h σ u ω * knDelta h σ v ω ∂μ =
      (2 / (B : ℝ)) * ((∑ j : Fin m, u j * v j) ^ 2 - ∑ j : Fin m, u j ^ 2 * v j ^ 2) := by
  have hexp : (fun ω => knDelta h σ u ω * knDelta h σ v ω) = fun ω =>
      4 * ∑ p ∈ upperPairs m ×ˢ upperPairs m,
        (u p.1.1 * u p.1.2 * (v p.2.1 * v p.2.2)) *
          (∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω * signPair σ (![p.1, p.2] t) ω) := by
    funext ω
    simp only [knDelta]
    have hmul4 :
        (2 * ∑ e₁ ∈ upperPairs m, hashInd h e₁ ω * signPair σ e₁ ω * (u e₁.1 * u e₁.2)) *
        (2 * ∑ e₂ ∈ upperPairs m, hashInd h e₂ ω * signPair σ e₂ ω * (v e₂.1 * v e₂.2)) =
        4 * ((∑ e₁ ∈ upperPairs m, hashInd h e₁ ω * signPair σ e₁ ω * (u e₁.1 * u e₁.2)) *
             (∑ e₂ ∈ upperPairs m, hashInd h e₂ ω * signPair σ e₂ ω * (v e₂.1 * v e₂.2))) := by ring
    rw [hmul4]
    congr 1
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hexp, integral_const_mul,
    integral_finsetSum _ fun p _ => integrable_pairTerm2 hB p.1 p.2 _]
  have hterm : ∀ p ∈ upperPairs m ×ˢ upperPairs m,
      ∫ ω, (u p.1.1 * u p.1.2 * (v p.2.1 * v p.2.2)) *
        (∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω * signPair σ (![p.1, p.2] t) ω) ∂μ =
      if p.1 = p.2 then (1 / (B : ℝ)) * ((u p.1.1 * v p.1.1) * (u p.1.2 * v p.1.2)) else 0 := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [integral_const_mul, hB.integral_prod_hash_mul_sign]
    by_cases heq : p.1 = p.2
    · have hall : ∀ w : Fin m, Even (edgeDeg ![p.1, p.2] w) :=
        (even_edgeDeg_two_iff' hp.1 hp.2).mpr heq
      rw [if_pos hall, if_pos heq, mul_one]
      have hsq : (fun ω => ∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω) =
          fun ω => hashInd h p.1 ω := by
        funext ω
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← heq, hashInd]
        split_ifs <;> norm_num
      rw [hsq, hB.integral_hashInd hBpos (mem_upperPairs.mp hp.1).ne, ← heq]; ring
    · have hnot : ¬ ∀ w : Fin m, Even (edgeDeg ![p.1, p.2] w) := by
        rwa [even_edgeDeg_two_iff' hp.1 hp.2]
      rw [if_neg hnot, if_neg heq, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  have hinner : ∀ e₁ ∈ upperPairs m,
      (∑ e₂ ∈ upperPairs m,
        if e₁ = e₂ then (1 / (B : ℝ)) * ((u e₁.1 * v e₁.1) * (u e₁.2 * v e₁.2)) else 0) =
      (1 / (B : ℝ)) * ((u e₁.1 * v e₁.1) * (u e₁.2 * v e₁.2)) := fun e₁ he₁ => by
    rw [Finset.sum_ite_eq, if_pos he₁]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have h2 := two_mul_sum_upperPairs (fun j => u j * v j)
  have hpow2 : (∑ j : Fin m, (u j * v j) ^ 2) = ∑ j : Fin m, u j ^ 2 * v j ^ 2 :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hpow2] at h2
  calc 4 * (1 / (B : ℝ) * ∑ e ∈ upperPairs m, (u e.1 * v e.1) * (u e.2 * v e.2))
      = (2 / (B : ℝ)) * (2 * ∑ e ∈ upperPairs m, (u e.1 * v e.1) * (u e.2 * v e.2)) := by ring
    _ = (2 / (B : ℝ)) * ((∑ j : Fin m, u j * v j) ^ 2 - ∑ j : Fin m, u j ^ 2 * v j ^ 2) := by rw [h2]

/-- Elementary Cauchy–Schwarz inequality on `Fin m`: `(∑ j, u j * v j)² ≤ (∑ j, u j²) * (∑ j, v j²)`. -/
private theorem sum_mul_sq_le_sq_mul_sq' {m : ℕ} (u v : Fin m → ℝ) :
    (∑ j : Fin m, u j * v j) ^ 2 ≤ (∑ j : Fin m, u j ^ 2) * (∑ j : Fin m, v j ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

/-- Structural measurability of `knDelta h σ u`. -/
private theorem measurable_knDelta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u : Fin m → ℝ) :
    Measurable (knDelta h σ u) := by
  unfold knDelta
  refine measurable_const.mul (Finset.measurable_sum _ fun e _ => ?_)
  have mh : Measurable (hashInd h e) :=
    Measurable.ite (measurableSet_eq_fun (hB.hash_unif e.1).measurable
      (hB.hash_unif e.2).measurable) measurable_const measurable_const
  have ms : Measurable (signPair σ e) :=
    (Measurable.of_discrete.comp (hB.sign_rad e.1).measurable).mul
      (Measurable.of_discrete.comp (hB.sign_rad e.2).measurable)
  exact (mh.mul ms).mul_const (u e.1 * u e.2)

/-- Integrability of `knDelta h σ u * knDelta h σ v`. -/
private theorem integrable_knDelta_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u v : Fin m → ℝ) :
    Integrable (fun ω => knDelta h σ u ω * knDelta h σ v ω) μ := by
  have hexp : (fun ω => knDelta h σ u ω * knDelta h σ v ω) = fun ω =>
      4 * ∑ p ∈ upperPairs m ×ˢ upperPairs m,
        (u p.1.1 * u p.1.2 * (v p.2.1 * v p.2.2)) *
          (∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω * signPair σ (![p.1, p.2] t) ω) := by
    funext ω; simp only [knDelta]
    have hmul4 :
        (2 * ∑ e₁ ∈ upperPairs m, hashInd h e₁ ω * signPair σ e₁ ω * (u e₁.1 * u e₁.2)) *
        (2 * ∑ e₂ ∈ upperPairs m, hashInd h e₂ ω * signPair σ e₂ ω * (v e₂.1 * v e₂.2)) =
        4 * ((∑ e₁ ∈ upperPairs m, hashInd h e₁ ω * signPair σ e₁ ω * (u e₁.1 * u e₁.2)) *
             (∑ e₂ ∈ upperPairs m, hashInd h e₂ ω * signPair σ e₂ ω * (v e₂.1 * v e₂.2))) := by ring
    rw [hmul4]; congr 1
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [hexp]
  exact Integrable.const_mul (integrable_finsetSum _ fun p _ => integrable_pairTerm2 hB p.1 p.2 _) 4

/-- Integrability of `knDelta h σ u`. -/
private theorem integrable_knDelta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u : Fin m → ℝ) :
    Integrable (knDelta h σ u) μ := by
  let C : ℝ := 2 * ∑ e ∈ upperPairs m, |u e.1 * u e.2|
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ j ω : ℝ)| = 1 := by
    rw [ae_all_iff]; intro j
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  refine Integrable.mono' (integrable_const C) (measurable_knDelta hB u).aestronglyMeasurable ?_
  filter_upwards [hall] with ω hω
  rw [Real.norm_eq_abs]
  unfold knDelta
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_))
    (by norm_num)
  rw [abs_mul, abs_mul]
  have hh : |hashInd h e ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
  have hs : |signPair σ e ω| = 1 := by simp only [signPair, abs_mul, hω e.1, hω e.2, mul_one]
  rw [hs, mul_one]
  exact mul_le_of_le_one_left (abs_nonneg _) hh

/-- **Single-Block Shared-Matrix Variance Bound:**
Across `M` parallel blocks sharing a single Kane–Nelson block `(h, σ)` of `B > 0` buckets:
`E[(∑ k, Δ(X k))²] ≤ (2 / B) · (‖X‖_F²)²` — independent of `M` and `m`! -/
theorem shared_sum_delta_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M B m : ℕ} (hBpos : 0 < B)
    {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (X : Fin M → Fin m → ℝ) :
    ∫ ω, (∑ k : Fin M, knDelta h σ (X k) ω) ^ 2 ∂μ ≤ (2 / (B : ℝ)) * (matSqNorm X) ^ 2 := by
  have hexp : (fun ω => (∑ k : Fin M, knDelta h σ (X k) ω) ^ 2) = fun ω =>
      ∑ p ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)),
        knDelta h σ (X p.1) ω * knDelta h σ (X p.2) ω := by
    funext ω; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hexp, integral_finsetSum _ fun p _ => integrable_knDelta_mul hB (X p.1) (X p.2)]
  have hterm : ∀ p ∈ (Finset.univ : Finset (Fin M)) ×ˢ (Finset.univ : Finset (Fin M)),
      ∫ ω, knDelta h σ (X p.1) ω * knDelta h σ (X p.2) ω ∂μ ≤
        (2 / (B : ℝ)) * ((∑ j : Fin m, (X p.1 j) ^ 2) * (∑ j : Fin m, (X p.2 j) ^ 2)) := by
    intro p _
    rw [knDelta_mul_integral hBpos hB (X p.1) (X p.2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcs := sum_mul_sq_le_sq_mul_sq' (X p.1) (X p.2)
    have hnn : 0 ≤ ∑ j : Fin m, (X p.1 j) ^ 2 * (X p.2 j) ^ 2 :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  calc ∑ p ∈ Finset.univ ×ˢ Finset.univ, ∫ ω, knDelta h σ (X p.1) ω * knDelta h σ (X p.2) ω ∂μ
      ≤ ∑ p ∈ Finset.univ ×ˢ Finset.univ,
          (2 / (B : ℝ)) * ((∑ j : Fin m, (X p.1 j) ^ 2) * (∑ j : Fin m, (X p.2 j) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = (2 / (B : ℝ)) * (matSqNorm X) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product]
        dsimp only
        rw [← Finset.sum_mul_sum, ← sq]
        rfl

/-- **Exact Multi-Block Shared-Matrix Stage Variance Bound (`(2s / B) · ‖X‖_F⁴`):**
For any `IsKNMatrix h σ μ` (`s` independent blocks of `B > 0` rows) applied in parallel to
`M` blocks `X : Fin M → Fin m → ℝ`:
`E[(‖(I_M ⊗ Ψ) X‖₂² - s · ‖X‖_F²)²] ≤ (2s / B) · (‖X‖_F²)²`!
Notice the relative variance `Var / E² ≤ 2 / (s · B) = 2 / c_out` is **completely independent of
both the number of parallel blocks `M` and the block width `m`**! -/
theorem stageEnergy_variance_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M s B m : ℕ} (hBpos : 0 < B)
    {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (X : Fin M → Fin m → ℝ) :
    ∫ ω, (knStageEnergy h σ X ω - (s : ℝ) * matSqNorm X) ^ 2 ∂μ ≤
      (2 * (s : ℝ) / (B : ℝ)) * (matSqNorm X) ^ 2 := by
  let D : Fin s → Ω → ℝ := fun b ω => ∑ k : Fin M, knDelta (h b) (σ b) (X k) ω
  have hDiff_ae : (fun ω => (knStageEnergy h σ X ω - (s : ℝ) * matSqNorm X) ^ 2) =ᵐ[μ]
      fun ω => (∑ b : Fin s, D b ω) ^ 2 := by
    have hall : ∀ᵐ ω ∂μ, ∀ k : Fin M, ∀ b : Fin s,
        knBlockEnergy (h b) (σ b) (X k) ω =
          (∑ j : Fin m, (X k j) ^ 2) + knDelta (h b) (σ b) (X k) ω := by
      rw [ae_all_iff]; intro k
      rw [ae_all_iff]; intro b
      exact knBlockEnergy_eq_ae (hM.block b) (X k)
    filter_upwards [hall] with ω hω
    have hsum : knStageEnergy h σ X ω = (s : ℝ) * matSqNorm X + ∑ b : Fin s, D b ω := by
      unfold knStageEnergy matSqNorm D
      simp_rw [hω, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [hsum]; ring
  rw [integral_congr_ae hDiff_ae]
  -- Independence of `D b` across `b : Fin s` from `hM.blocks_indep`!
  have hD_indep : iIndepFun D μ := by
    let g : (Fin m → Fin B) × (Fin m → ℤ) → ℝ := fun p =>
      ∑ k : Fin M, 2 * ∑ e ∈ upperPairs m,
        (if p.1 e.1 = p.1 e.2 then (1 : ℝ) else 0) * ((p.2 e.1 : ℝ) * (p.2 e.2 : ℝ)) *
        (X k e.1 * X k e.2)
    have hEq : (fun b => g ∘ (fun ω => (fun j => h b j ω, fun j => σ b j ω))) = D := by
      funext b ω; rfl
    rw [← hEq]
    exact hM.blocks_indep.comp (fun _ => g) (fun _ => Measurable.of_discrete)
  have hD_meas : ∀ b : Fin s, Measurable (D b) := fun b =>
    Finset.measurable_sum Finset.univ fun k _ => measurable_knDelta (hM.block b) (X k)
  have hD_int : ∀ b : Fin s, Integrable (D b) μ := fun b =>
    integrable_finsetSum _ fun k _ => integrable_knDelta (hM.block b) (X k)
  have hD_zero : ∀ b : Fin s, ∫ ω, D b ω ∂μ = 0 := fun b => by
    unfold D
    rw [integral_finsetSum _ fun k _ => integrable_knDelta (hM.block b) (X k)]
    exact Finset.sum_eq_zero fun k _ => (hM.block b).knDelta_integral (X k)
  have hD_mul_int : ∀ b₁ b₂ : Fin s, Integrable (fun ω => D b₁ ω * D b₂ ω) μ := by
    intro b₁ b₂
    let C : ℝ := ∑ k : Fin M, 2 * ∑ e ∈ upperPairs m, |X k e.1 * X k e.2|
    have hD_bound : ∀ b : Fin s, ∀ᵐ ω ∂μ, |D b ω| ≤ C := by
      intro b
      have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ b j ω : ℝ)| = 1 := by
        rw [ae_all_iff]; intro j
        filter_upwards [((hM.block b).sign_rad j).mem] with ω hω
        rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
      filter_upwards [hall] with ω hω
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      unfold knDelta
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_left
        ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)) (by norm_num)
      rw [abs_mul, abs_mul]
      have hh : |hashInd (h b) e ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
      have hs : |signPair (σ b) e ω| = 1 := by
        simp only [signPair, abs_mul, hω e.1, hω e.2, mul_one]
      rw [hs, mul_one]
      exact mul_le_of_le_one_left (abs_nonneg _) hh
    refine Integrable.mono' (integrable_const (C * C))
      ((hD_meas b₁).mul (hD_meas b₂)).aestronglyMeasurable ?_
    filter_upwards [hD_bound b₁, hD_bound b₂] with ω hb₁ hb₂
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hb₁ hb₂ (abs_nonneg _) ((abs_nonneg _).trans hb₁)
  have hexp : (fun ω => (∑ b : Fin s, D b ω) ^ 2) = fun ω =>
      ∑ p ∈ (Finset.univ : Finset (Fin s)) ×ˢ (Finset.univ : Finset (Fin s)), D p.1 ω * D p.2 ω := by
    funext ω; rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  rw [hexp, integral_finsetSum _ fun p _ => hD_mul_int p.1 p.2, Finset.sum_product]
  have hcross : ∀ b₁ : Fin s, ∑ b₂ : Fin s, ∫ ω, D b₁ ω * D b₂ ω ∂μ = ∫ ω, (D b₁ ω) ^ 2 ∂μ := by
    intro b₁
    rw [Finset.sum_eq_single b₁]
    · simp_rw [sq]
    · intro b₂ _ hne
      rw [(hD_indep.indepFun hne.symm).integral_fun_mul_eq_mul_integral
        (hD_meas b₁).aestronglyMeasurable (hD_meas b₂).aestronglyMeasurable,
        hD_zero b₁, zero_mul]
    · intro habs; exact (habs (Finset.mem_univ b₁)).elim
  simp_rw [hcross]
  calc ∑ b : Fin s, ∫ ω, (D b ω) ^ 2 ∂μ
      ≤ ∑ _b : Fin s, (2 / (B : ℝ)) * (matSqNorm X) ^ 2 :=
        Finset.sum_le_sum fun b _ => shared_sum_delta_sq_le hBpos (hM.block b) X
    _ = (2 * (s : ℝ) / (B : ℝ)) * (matSqNorm X) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-! ### 3. Multi-Stage Composition on Product Probability Spaces (Exact Multiplier + Tails) -/

/-- **Two-Stage Product-Measure Energy Multiplier:**
If stage 2 has conditional expected energy `c₂ · E₁(ω₁)` for every outcome `ω₁` of stage 1,
then the joint expectation on `μ₁.prod μ₂` is `c₂ · E[E₁]`. -/
theorem prod_energy_integral {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Ω₁ → ℝ} {F : Ω₁ × Ω₂ → ℝ} {c₂ : ℝ}
    (hF_int : Integrable F (μ₁.prod μ₂))
    (hcond : ∀ ω₁ : Ω₁, ∫ ω₂, F (ω₁, ω₂) ∂μ₂ = c₂ * E₁ ω₁) :
    ∫ p, F p ∂(μ₁.prod μ₂) = c₂ * ∫ ω₁, E₁ ω₁ ∂μ₁ := by
  rw [integral_prod F hF_int]
  simp_rw [hcond, integral_const_mul]

/-- **4-Stage Exact Expected Squared-Norm Multiplier (`s₀ · s₁ · s₂ · s₃`):**
Iterates `prod_energy_integral` across 4 independent stages `(μ₀, μ₁, μ₂, μ₃)`. -/
theorem fourStage_energy_integral
    {Ω₀ Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {E₀ : ℝ}
    {E₁ : Ω₀ → ℝ}
    {E₂ : Ω₀ × Ω₁ → ℝ}
    {E₃ : (Ω₀ × Ω₁) × Ω₂ → ℝ}
    {E₄ : ((Ω₀ × Ω₁) × Ω₂) × Ω₃ → ℝ}
    {s₀ s₁ s₂ s₃ : ℝ}
    (hI₂ : Integrable E₂ (μ₀.prod μ₁))
    (hI₃ : Integrable E₃ ((μ₀.prod μ₁).prod μ₂))
    (hI₄ : Integrable E₄ (((μ₀.prod μ₁).prod μ₂).prod μ₃))
    (h0 : ∫ ω₀, E₁ ω₀ ∂μ₀ = s₀ * E₀)
    (h1 : ∀ ω₀, ∫ ω₁, E₂ (ω₀, ω₁) ∂μ₁ = s₁ * E₁ ω₀)
    (h2 : ∀ p, ∫ ω₂, E₃ (p, ω₂) ∂μ₂ = s₂ * E₂ p)
    (h3 : ∀ q, ∫ ω₃, E₄ (q, ω₃) ∂μ₃ = s₃ * E₃ q) :
    ∫ r, E₄ r ∂(((μ₀.prod μ₁).prod μ₂).prod μ₃) = (s₀ * s₁ * s₂ * s₃) * E₀ := by
  rw [prod_energy_integral hI₄ h3,
      prod_energy_integral hI₃ h2,
      prod_energy_integral hI₂ h1, h0]
  ring

/-- **Two-Stage Conditional Lower-Tail Composition (Tonelli Union Bound):**
If Stage 1 preserves norm `> α₁ · E₀` except w.p. `≤ ε₁`, and conditioned on ANY outcome `ω₁` with
`α₁ · E₀ < E₁ ω₁` Stage 2 preserves norm `> α₂ · E₁ ω₁` except w.p. `≤ ε₂`, then the composed
two-stage map preserves norm `> (α₁ · α₂) · E₀` except w.p. `≤ ε₁ + ε₂`. -/
theorem prod_lower_tail_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Ω₁ → ℝ} {E₂ : Ω₁ × Ω₂ → ℝ} {E₀ α₁ α₂ ε₁ ε₂ : ℝ}
    (hα₂ : 0 ≤ α₂) (hε₂ : 0 ≤ ε₂)
    (hE₁_meas : Measurable E₁) (hE₂_meas : Measurable E₂)
    (h1 : μ₁.real {ω₁ | E₁ ω₁ ≤ α₁ * E₀} ≤ ε₁)
    (h2 : ∀ ω₁, α₁ * E₀ < E₁ ω₁ → μ₂.real {ω₂ | E₂ (ω₁, ω₂) ≤ α₂ * E₁ ω₁} ≤ ε₂) :
    (μ₁.prod μ₂).real {p | E₂ p ≤ (α₁ * α₂) * E₀} ≤ ε₁ + ε₂ := by
  let S₁ : Set (Ω₁ × Ω₂) := {p | E₁ p.1 ≤ α₁ * E₀}
  let S₂ : Set (Ω₁ × Ω₂) := {p | α₁ * E₀ < E₁ p.1 ∧ E₂ p ≤ α₂ * E₁ p.1}
  have hsub : {p : Ω₁ × Ω₂ | E₂ p ≤ (α₁ * α₂) * E₀} ⊆ S₁ ∪ S₂ := by
    intro p hp
    by_cases hle : E₁ p.1 ≤ α₁ * E₀
    · exact Or.inl hle
    · push Not at hle
      refine Or.inr ⟨hle, ?_⟩
      have hmul : (α₁ * α₂) * E₀ ≤ α₂ * E₁ p.1 := by nlinarith [hle, hα₂]
      exact hp.trans hmul
  have hS₁_meas : μ₁.prod μ₂ S₁ = μ₁ {ω₁ | E₁ ω₁ ≤ α₁ * E₀} := by
    have heq : S₁ = {ω₁ | E₁ ω₁ ≤ α₁ * E₀} ×ˢ (Set.univ : Set Ω₂) := by ext p; simp [S₁]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  have hS₁_real : (μ₁.prod μ₂).real S₁ ≤ ε₁ := by
    rw [measureReal_def, hS₁_meas, ← measureReal_def]; exact h1
  have hS₂_ms : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const (hE₁_meas.comp measurable_fst)).inter
      (measurableSet_le hE₂_meas (measurable_const.mul (hE₁_meas.comp measurable_fst)))
  have hS₂_enn : μ₁.prod μ₂ S₂ ≤ ENNReal.ofReal ε₂ := by
    rw [Measure.prod_apply hS₂_ms]
    have hslice : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S₂) ≤ ENNReal.ofReal ε₂ := by
      intro ω₁
      by_cases hgt : α₁ * E₀ < E₁ ω₁
      · have hpre : Prod.mk ω₁ ⁻¹' S₂ = {ω₂ | E₂ (ω₁, ω₂) ≤ α₂ * E₁ ω₁} := by
          ext ω₂; simp [S₂, hgt]
        rw [hpre]
        have hle := h2 ω₁ hgt
        rw [measureReal_def] at hle
        exact (ENNReal.ofReal_toReal (measure_ne_top μ₂ _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal hle)
      · have hpre : Prod.mk ω₁ ⁻¹' S₂ = ∅ := by ext ω₂; simp [S₂, hgt]
        rw [hpre, measure_empty]; exact zero_le
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S₂) ∂μ₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal ε₂ ∂μ₁ := lintegral_mono hslice
      _ = ENNReal.ofReal ε₂ := by rw [lintegral_const, measure_univ, mul_one]
  have hS₂_real : (μ₁.prod μ₂).real S₂ ≤ ε₂ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS₂_enn).trans_eq (ENNReal.toReal_ofReal hε₂)
  calc (μ₁.prod μ₂).real {p | E₂ p ≤ (α₁ * α₂) * E₀}
      ≤ (μ₁.prod μ₂).real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ (μ₁.prod μ₂).real S₁ + (μ₁.prod μ₂).real S₂ := measureReal_union_le S₁ S₂
    _ ≤ ε₁ + ε₂ := add_le_add hS₁_real hS₂_real

/-- **Two-Stage Conditional Upper-Tail Composition (Strict Tonelli Union Bound):**
Symmetric strict upper-tail composition for completeness across independent stages (valid even when
an intermediate vector vanishes, since `β * 0 < 0` is empty). -/
theorem prod_upper_tail_lt_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Ω₁ → ℝ} {E₂ : Ω₁ × Ω₂ → ℝ} {E₀ β₁ β₂ δ₁ δ₂ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hδ₂ : 0 ≤ δ₂)
    (hE₁_meas : Measurable E₁) (hE₂_meas : Measurable E₂)
    (h1 : μ₁.real {ω₁ | β₁ * E₀ < E₁ ω₁} ≤ δ₁)
    (h2 : ∀ ω₁, E₁ ω₁ ≤ β₁ * E₀ → μ₂.real {ω₂ | β₂ * E₁ ω₁ < E₂ (ω₁, ω₂)} ≤ δ₂) :
    (μ₁.prod μ₂).real {p | (β₁ * β₂) * E₀ < E₂ p} ≤ δ₁ + δ₂ := by
  let S₁ : Set (Ω₁ × Ω₂) := {p | β₁ * E₀ < E₁ p.1}
  let S₂ : Set (Ω₁ × Ω₂) := {p | E₁ p.1 ≤ β₁ * E₀ ∧ β₂ * E₁ p.1 < E₂ p}
  have hsub : {p : Ω₁ × Ω₂ | (β₁ * β₂) * E₀ < E₂ p} ⊆ S₁ ∪ S₂ := by
    intro p hp
    by_cases hgt : β₁ * E₀ < E₁ p.1
    · exact Or.inl hgt
    · push Not at hgt
      refine Or.inr ⟨hgt, ?_⟩
      have hmul : β₂ * E₁ p.1 ≤ (β₁ * β₂) * E₀ := by nlinarith [hgt, hβ₂]
      exact lt_of_le_of_lt hmul hp
  have hS₁_meas : μ₁.prod μ₂ S₁ = μ₁ {ω₁ | β₁ * E₀ < E₁ ω₁} := by
    have heq : S₁ = {ω₁ | β₁ * E₀ < E₁ ω₁} ×ˢ (Set.univ : Set Ω₂) := by ext p; simp [S₁]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  have hS₁_real : (μ₁.prod μ₂).real S₁ ≤ δ₁ := by
    rw [measureReal_def, hS₁_meas, ← measureReal_def]; exact h1
  have hS₂_ms : MeasurableSet S₂ :=
    (measurableSet_le (hE₁_meas.comp measurable_fst) measurable_const).inter
      (measurableSet_lt (measurable_const.mul (hE₁_meas.comp measurable_fst)) hE₂_meas)
  have hS₂_enn : μ₁.prod μ₂ S₂ ≤ ENNReal.ofReal δ₂ := by
    rw [Measure.prod_apply hS₂_ms]
    have hslice : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S₂) ≤ ENNReal.ofReal δ₂ := by
      intro ω₁
      by_cases hle' : E₁ ω₁ ≤ β₁ * E₀
      · have hpre : Prod.mk ω₁ ⁻¹' S₂ = {ω₂ | β₂ * E₁ ω₁ < E₂ (ω₁, ω₂)} := by
          ext ω₂; simp [S₂, hle']
        rw [hpre]
        have hle := h2 ω₁ hle'
        rw [measureReal_def] at hle
        exact (ENNReal.ofReal_toReal (measure_ne_top μ₂ _)).symm.le.trans
          (ENNReal.ofReal_le_ofReal hle)
      · have hpre : Prod.mk ω₁ ⁻¹' S₂ = ∅ := by ext ω₂; simp [S₂, hle']
        rw [hpre, measure_empty]; exact zero_le
    calc ∫⁻ ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S₂) ∂μ₁
        ≤ ∫⁻ _ω₁, ENNReal.ofReal δ₂ ∂μ₁ := lintegral_mono hslice
      _ = ENNReal.ofReal δ₂ := by rw [lintegral_const, measure_univ, mul_one]
  have hS₂_real : (μ₁.prod μ₂).real S₂ ≤ δ₂ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hS₂_enn).trans_eq (ENNReal.toReal_ofReal hδ₂)
  calc (μ₁.prod μ₂).real {p | (β₁ * β₂) * E₀ < E₂ p}
      ≤ (μ₁.prod μ₂).real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ (μ₁.prod μ₂).real S₁ + (μ₁.prod μ₂).real S₂ := measureReal_union_le S₁ S₂
    _ ≤ δ₁ + δ₂ := add_le_add hS₁_real hS₂_real

/-- **4-Stage Two-Sided Norm-Preservation Composition (0 axioms):**
Composes per-stage lower & upper tail bounds across 4 independent stages `(μ₀, μ₁, μ₂, μ₃)`. -/
theorem fourStage_two_sided_tail_le
    {Ω₀ Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {E₀ : ℝ}
    {E₁ : Ω₀ → ℝ}
    {E₂ : Ω₀ × Ω₁ → ℝ}
    {E₃ : (Ω₀ × Ω₁) × Ω₂ → ℝ}
    {E₄ : ((Ω₀ × Ω₁) × Ω₂) × Ω₃ → ℝ}
    {α₀ α₁ α₂ α₃ β₀ β₁ β₂ β₃ ε₀ ε₁ ε₂ ε₃ δ₀ δ₁ δ₂ δ₃ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα₃ : 0 ≤ α₃)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hδ₃ : 0 ≤ δ₃)
    (hM₁ : Measurable E₁) (hM₂ : Measurable E₂) (hM₃ : Measurable E₃) (hM₄ : Measurable E₄)
    (hlo0 : μ₀.real {ω₀ | E₁ ω₀ ≤ α₀ * E₀} ≤ ε₀)
    (hlo1 : ∀ ω₀, α₀ * E₀ < E₁ ω₀ → μ₁.real {ω₁ | E₂ (ω₀, ω₁) ≤ α₁ * E₁ ω₀} ≤ ε₁)
    (hlo2 : ∀ p, (α₀ * α₁) * E₀ < E₂ p → μ₂.real {ω₂ | E₃ (p, ω₂) ≤ α₂ * E₂ p} ≤ ε₂)
    (hlo3 : ∀ q, ((α₀ * α₁) * α₂) * E₀ < E₃ q → μ₃.real {ω₃ | E₄ (q, ω₃) ≤ α₃ * E₃ q} ≤ ε₃)
    (hhi0 : μ₀.real {ω₀ | β₀ * E₀ < E₁ ω₀} ≤ δ₀)
    (hhi1 : ∀ ω₀, E₁ ω₀ ≤ β₀ * E₀ → μ₁.real {ω₁ | β₁ * E₁ ω₀ < E₂ (ω₀, ω₁)} ≤ δ₁)
    (hhi2 : ∀ p, E₂ p ≤ (β₀ * β₁) * E₀ → μ₂.real {ω₂ | β₂ * E₂ p < E₃ (p, ω₂)} ≤ δ₂)
    (hhi3 : ∀ q, E₃ q ≤ ((β₀ * β₁) * β₂) * E₀ → μ₃.real {ω₃ | β₃ * E₃ q < E₄ (q, ω₃)} ≤ δ₃) :
    (((μ₀.prod μ₁).prod μ₂).prod μ₃).real
      {r | E₄ r ≤ (α₀ * α₁ * α₂ * α₃) * E₀ ∨ (β₀ * β₁ * β₂ * β₃) * E₀ < E₄ r} ≤
        (ε₀ + ε₁ + ε₂ + ε₃) + (δ₀ + δ₁ + δ₂ + δ₃) := by
  have hlo01 := prod_lower_tail_le hα₁ hε₁ hM₁ hM₂ hlo0 hlo1
  have hlo012 := prod_lower_tail_le hα₂ hε₂ hM₂ hM₃ hlo01 hlo2
  have hlo0123 := prod_lower_tail_le hα₃ hε₃ hM₃ hM₄ hlo012 hlo3
  have hhi01 := prod_upper_tail_lt_le hβ₁ hδ₁ hM₁ hM₂ hhi0 hhi1
  have hhi012 := prod_upper_tail_lt_le hβ₂ hδ₂ hM₂ hM₃ hhi01 hhi2
  have hhi0123 := prod_upper_tail_lt_le hβ₃ hδ₃ hM₃ hM₄ hhi012 hhi3
  have hunion := measureReal_union_le (μ := ((μ₀.prod μ₁).prod μ₂).prod μ₃)
    {r | E₄ r ≤ (α₀ * α₁ * α₂ * α₃) * E₀} {r | (β₀ * β₁ * β₂ * β₃) * E₀ < E₄ r}
  have heq_lo : (((α₀ * α₁) * α₂) * α₃) * E₀ = (α₀ * α₁ * α₂ * α₃) * E₀ := by ring
  have heq_hi : (((β₀ * β₁) * β₂) * β₃) * E₀ = (β₀ * β₁ * β₂ * β₃) * E₀ := by ring
  rw [heq_lo] at hlo0123
  rw [heq_hi] at hhi0123
  calc (((μ₀.prod μ₁).prod μ₂).prod μ₃).real
        {r | E₄ r ≤ (α₀ * α₁ * α₂ * α₃) * E₀ ∨ (β₀ * β₁ * β₂ * β₃) * E₀ < E₄ r}
      ≤ (((μ₀.prod μ₁).prod μ₂).prod μ₃).real {r | E₄ r ≤ (α₀ * α₁ * α₂ * α₃) * E₀} +
        (((μ₀.prod μ₁).prod μ₂).prod μ₃).real {r | (β₀ * β₁ * β₂ * β₃) * E₀ < E₄ r} := hunion
    _ ≤ (ε₀ + ε₁ + ε₂ + ε₃) + (δ₀ + δ₁ + δ₂ + δ₃) := by linarith

/-! ### 4. Concrete Cerberus / Peregrine & 126-Bit 4-Stage Instantiations (0 axioms!) -/

/-- **Cerberus / Peregrine Parameter Summary (`s₀=4, s₁=4, s₂=4, s₃=16`, `c_mid=32`, `n_out=160`):**
1. Intermediate stage `t ∈ {0, 1, 2}` (`s = 4, B = 8, c_mid = 32`):
   `E = 4 · ‖X‖_F²`, `Var ≤ 1 · ‖X‖_F⁴` (relative variance `≤ 1/16`).
2. Final stage `t = 3` (`s = 16, B = 10, n_out = 160`):
   `E = 16 · ‖X‖_F²`, `Var ≤ (16/5) · ‖X‖_F⁴` (relative variance `≤ 1/80`).
3. 4-stage composed multiplier: `4 · 4 · 4 · 16 = 1024`. -/
theorem cerberus_peregrine_stage_moments
    {Ω_mid Ω_fin : Type*} [MeasurableSpace Ω_mid] [MeasurableSpace Ω_fin]
    {μ_mid : Measure Ω_mid} {μ_fin : Measure Ω_fin}
    [IsProbabilityMeasure μ_mid] [IsProbabilityMeasure μ_fin]
    {M_mid m_mid M_fin m_fin : ℕ}
    {h_mid : Fin 4 → Fin m_mid → Ω_mid → Fin 8} {σ_mid : Fin 4 → Fin m_mid → Ω_mid → ℤ}
    {h_fin : Fin 16 → Fin m_fin → Ω_fin → Fin 10} {σ_fin : Fin 16 → Fin m_fin → Ω_fin → ℤ}
    (hMid : IsKNMatrix h_mid σ_mid μ_mid)
    (hFin : IsKNMatrix h_fin σ_fin μ_fin)
    (X_mid : Fin M_mid → Fin m_mid → ℝ) (X_fin : Fin M_fin → Fin m_fin → ℝ) :
    (∫ ω, knStageEnergy h_mid σ_mid X_mid ω ∂μ_mid = 4 * matSqNorm X_mid) ∧
    (∫ ω, (knStageEnergy h_mid σ_mid X_mid ω - 4 * matSqNorm X_mid) ^ 2 ∂μ_mid ≤
      1 * (matSqNorm X_mid) ^ 2) ∧
    (∫ ω, knStageEnergy h_fin σ_fin X_fin ω ∂μ_fin = 16 * matSqNorm X_fin) ∧
    (∫ ω, (knStageEnergy h_fin σ_fin X_fin ω - 16 * matSqNorm X_fin) ^ 2 ∂μ_fin ≤
      (16 / 5 : ℝ) * (matSqNorm X_fin) ^ 2) ∧
    ((4 : ℝ) * 4 * 4 * 16 = 1024) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · simpa using stageEnergy_integral hMid X_mid
  · have hv := stageEnergy_variance_le (by norm_num : 0 < 8) hMid X_mid
    norm_num at hv ⊢
    exact hv
  · simpa using stageEnergy_integral hFin X_fin
  · have hv := stageEnergy_variance_le (by norm_num : 0 < 10) hFin X_fin
    norm_num at hv ⊢
    exact hv

/-- Integer vector application of an `s × B` Kane–Nelson matrix `Ψ` producing `Fin (s * B) → ℤ`. -/
def knMatrixVec {Ω : Type*} {s B m : ℕ} (h : Fin s → Fin m → Ω → Fin B)
    (σ : Fin s → Fin m → Ω → ℤ) (w : Fin m → ℤ) (ω : Ω) : Fin (s * B) → ℤ :=
  fun idx => knBlockCoord (h (Fin.divNat idx)) (σ (Fin.divNat idx)) w (Fin.modNat idx) ω

theorem knMatrixVec_sqNorm_eq {Ω : Type*} {s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (ω : Ω) :
    sqNorm (knMatrixVec h σ w ω) =
      ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω := by
  unfold sqNorm knMatrixVec
  have hbij : ∑ idx : Fin (s * B),
        ((knBlockCoord (h (Fin.divNat idx)) (σ (Fin.divNat idx)) w (Fin.modNat idx) ω : ℤ) : ℝ) ^ 2 =
      ∑ p : Fin s × Fin B, ((knBlockCoord (h p.1) (σ p.1) w p.2 ω : ℤ) : ℝ) ^ 2 := by
    refine Fintype.sum_equiv (finProdFinEquiv.symm) _ _ fun idx => ?_
    rfl
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [knBlockEnergy_intCast, sqNorm]
  rfl

private theorem measurable_knMatrixVec_gen {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {s B m' : ℕ} {hh : Fin s → Fin m' → Ω' → Fin B} {ss : Fin s → Fin m' → Ω' → ℤ}
    (hMM : IsKNMatrix hh ss μ') :
    Measurable (fun p : (Fin m' → ℤ) × Ω' => knMatrixVec hh ss p.1 p.2) := by
  unfold knMatrixVec knBlockCoord
  refine measurable_pi_lambda _ fun idx => Finset.measurable_sum Finset.univ fun j _ => ?_
  exact Measurable.ite
    (measurableSet_eq_fun (((hMM.block (Fin.divNat idx)).hash_unif j).measurable.comp measurable_snd)
      measurable_const)
    ((((hMM.block (Fin.divNat idx)).sign_rad j).measurable.comp measurable_snd).mul
      ((measurable_pi_apply j).comp measurable_fst))
    measurable_const

private theorem measurable_knStep {Ω_prev Ω_cur : Type*}
    [MeasurableSpace Ω_prev] [MeasurableSpace Ω_cur] {μ_cur : Measure Ω_cur}
    {s B m' : ℕ} {hh : Fin s → Fin m' → Ω_cur → Fin B} {ss : Fin s → Fin m' → Ω_cur → ℤ}
    (hMM : IsKNMatrix hh ss μ_cur) {v_prev : Ω_prev → (Fin m' → ℤ)}
    (hv : Measurable v_prev) :
    Measurable (fun p : Ω_prev × Ω_cur => knMatrixVec hh ss (v_prev p.1) p.2) :=
  (measurable_knMatrixVec_gen hMM).comp ((hv.comp measurable_fst).prodMk measurable_snd)

private theorem measurable_l2Norm_comp {Ω' : Type*} [MeasurableSpace Ω'] {k : ℕ}
    {f : Ω' → (Fin k → ℤ)} (hf : Measurable f) :
    Measurable (fun ω => l2Norm (f ω)) := by
  unfold l2Norm sqNorm
  refine Real.continuous_sqrt.measurable.comp (Finset.measurable_sum Finset.univ fun i _ => ?_)
  exact ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ))).comp
    ((measurable_pi_apply i).comp hf)).pow_const 2

private theorem knStage_32x32_lo {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {m' : ℕ}
    {hh : Fin 32 → Fin m' → Ω' → Fin 32} {ss : Fin 32 → Fin m' → Ω' → ℤ}
    (hMM : IsKNMatrix hh ss μ') (x : Fin m' → ℤ) (hx : x ≠ 0) :
    μ'.real {ω' | l2Norm (knMatrixVec hh ss x ω') ≤ Real.sqrt 5 * l2Norm x} ≤
      (2 : ℝ) ^ (-(129 : ℤ)) := by
  have hsub : {ω' | l2Norm (knMatrixVec hh ss x ω') ≤ Real.sqrt 5 * l2Norm x} ⊆
      {ω' | ∑ b : Fin 32, knBlockEnergy (hh b) (ss b) (fun j => (x j : ℝ)) ω' ≤ 5 * sqNorm x} := by
    intro ω' hω'
    change _ ≤ 5 * sqNorm x
    have hsq : l2Norm (knMatrixVec hh ss x ω') ^ 2 ≤ (Real.sqrt 5 * l2Norm x) ^ 2 :=
      pow_le_pow_left₀ (l2Norm_nonneg _) hω' 2
    rw [l2Norm_sq, knMatrixVec_sqNorm_eq, mul_pow,
      Real.sq_sqrt (by norm_num), l2Norm_sq] at hsq
    exact hsq
  exact (measureReal_mono hsub).trans (hMM.case1_lower_tail_32x32 x hx)

private theorem knStage_32x32_hi {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    [IsProbabilityMeasure μ'] {m' : ℕ}
    {hh : Fin 32 → Fin m' → Ω' → Fin 32} {ss : Fin 32 → Fin m' → Ω' → ℤ}
    (hMM : IsKNMatrix hh ss μ') (x : Fin m' → ℤ) :
    μ'.real {ω' | 11 * l2Norm x < l2Norm (knMatrixVec hh ss x ω')} ≤
      (2 : ℝ) ^ (-(129 : ℤ)) := by
  by_cases hx : x = 0
  · subst hx
    have hempty : {ω' | 11 * l2Norm (0 : Fin m' → ℤ) < l2Norm (knMatrixVec hh ss 0 ω')} = ∅ := by
      ext ω'
      simp [l2Norm, sqNorm, knMatrixVec, knBlockCoord]
    rw [hempty, measureReal_empty]; positivity
  · have heq : ∀ ω', l2Norm (knMatrixVec hh ss x ω') = knMatrixL2Norm hh ss x ω' := by
      intro ω'; unfold l2Norm knMatrixL2Norm
      rw [knMatrixVec_sqNorm_eq]
    simp_rw [heq]
    have hsub : {ω' | 11 * l2Norm x < knMatrixL2Norm hh ss x ω'} ⊆
        {ω' | 11 * l2Norm x ≤ knMatrixL2Norm hh ss x ω'} :=
      fun _ (h : 11 * l2Norm x < knMatrixL2Norm hh ss x _) => le_of_lt h
    exact (measureReal_mono hsub).trans (knMatrix_upper_tail_1024_129 hMM x hx)

/-- **Concrete 0-Axiom 126-Bit 4-Stage Composed Kane–Nelson Theorem (`32 × 32` per stage):**
Composing 4 independent `32 × 32` Kane–Nelson projections `Ψ₃ ∘ Ψ₂ ∘ Ψ₁ ∘ Ψ₀` on ANY nonzero
integer vector `w : Fin m → ℤ` preserves the ℓ₂ norm two-sidedly with failure probability `≤ 2⁻¹²⁶`:
`Pr[‖Π₄(w)‖₂ ≤ 25 · ‖w‖₂ ∨ 14641 · ‖w‖₂ < ‖Π₄(w)‖₂] ≤ 2⁻¹²⁶` (0 axioms, 0 `sorry`). -/
theorem fourStage_kn_1024_two_sided
    {Ω₀ Ω₁ Ω₂ Ω₃ : Type*}
    [MeasurableSpace Ω₀] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Ω₃]
    {μ₀ : Measure Ω₀} {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {μ₃ : Measure Ω₃}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] [IsProbabilityMeasure μ₃]
    {m : ℕ}
    {h₀ : Fin 32 → Fin m → Ω₀ → Fin 32} {σ₀ : Fin 32 → Fin m → Ω₀ → ℤ}
    {h₁ : Fin 32 → Fin (32 * 32) → Ω₁ → Fin 32} {σ₁ : Fin 32 → Fin (32 * 32) → Ω₁ → ℤ}
    {h₂ : Fin 32 → Fin (32 * 32) → Ω₂ → Fin 32} {σ₂ : Fin 32 → Fin (32 * 32) → Ω₂ → ℤ}
    {h₃ : Fin 32 → Fin (32 * 32) → Ω₃ → Fin 32} {σ₃ : Fin 32 → Fin (32 * 32) → Ω₃ → ℤ}
    (hM₀ : IsKNMatrix h₀ σ₀ μ₀) (hM₁ : IsKNMatrix h₁ σ₁ μ₁)
    (hM₂ : IsKNMatrix h₂ σ₂ μ₂) (hM₃ : IsKNMatrix h₃ σ₃ μ₃)
    (w : Fin m → ℤ) (hw : w ≠ 0) :
    let v₁ : Ω₀ → (Fin (32 * 32) → ℤ) := fun ω₀ => knMatrixVec h₀ σ₀ w ω₀
    let v₂ : Ω₀ × Ω₁ → (Fin (32 * 32) → ℤ) := fun p => knMatrixVec h₁ σ₁ (v₁ p.1) p.2
    let v₃ : (Ω₀ × Ω₁) × Ω₂ → (Fin (32 * 32) → ℤ) := fun q => knMatrixVec h₂ σ₂ (v₂ q.1) q.2
    let v₄ : ((Ω₀ × Ω₁) × Ω₂) × Ω₃ → (Fin (32 * 32) → ℤ) := fun r => knMatrixVec h₃ σ₃ (v₃ r.1) r.2
    (((μ₀.prod μ₁).prod μ₂).prod μ₃).real
      {r | l2Norm (v₄ r) ≤ 25 * l2Norm w ∨ 14641 * l2Norm w < l2Norm (v₄ r)} ≤
        (2 : ℝ) ^ (-(126 : ℤ)) := by
  intro v₁ v₂ v₃ v₄
  have hm_v1 : Measurable v₁ :=
    (measurable_knMatrixVec_gen hM₀).comp (measurable_const.prodMk measurable_id)
  have hm_v2 : Measurable v₂ := measurable_knStep hM₁ hm_v1
  have hm_v3 : Measurable v₃ := measurable_knStep hM₂ hm_v2
  have hm_v4 : Measurable v₄ := measurable_knStep hM₃ hm_v3
  have hM₁_norm : Measurable (fun ω₀ => l2Norm (v₁ ω₀)) := measurable_l2Norm_comp hm_v1
  have hM₂_norm : Measurable (fun p => l2Norm (v₂ p)) := measurable_l2Norm_comp hm_v2
  have hM₃_norm : Measurable (fun q => l2Norm (v₃ q)) := measurable_l2Norm_comp hm_v3
  have hM₄_norm : Measurable (fun r => l2Norm (v₄ r)) := measurable_l2Norm_comp hm_v4
  have hne_of_pos : ∀ {m' : ℕ} {x : Fin m' → ℤ}, 0 < l2Norm x → x ≠ 0 := by
    intro m' x hpos hx0; subst hx0
    simp [l2Norm, sqNorm] at hpos
  have hcomp := fourStage_two_sided_tail_le
    (μ₀ := μ₀) (μ₁ := μ₁) (μ₂ := μ₂) (μ₃ := μ₃)
    (E₀ := l2Norm w)
    (E₁ := fun ω₀ => l2Norm (v₁ ω₀))
    (E₂ := fun p => l2Norm (v₂ p))
    (E₃ := fun q => l2Norm (v₃ q))
    (E₄ := fun r => l2Norm (v₄ r))
    (α₀ := Real.sqrt 5) (α₁ := Real.sqrt 5) (α₂ := Real.sqrt 5) (α₃ := Real.sqrt 5)
    (β₀ := 11) (β₁ := 11) (β₂ := 11) (β₃ := 11)
    (ε₀ := (2 : ℝ) ^ (-(129 : ℤ))) (ε₁ := (2 : ℝ) ^ (-(129 : ℤ)))
    (ε₂ := (2 : ℝ) ^ (-(129 : ℤ))) (ε₃ := (2 : ℝ) ^ (-(129 : ℤ)))
    (δ₀ := (2 : ℝ) ^ (-(129 : ℤ))) (δ₁ := (2 : ℝ) ^ (-(129 : ℤ)))
    (δ₂ := (2 : ℝ) ^ (-(129 : ℤ))) (δ₃ := (2 : ℝ) ^ (-(129 : ℤ)))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (by norm_num) (by norm_num) (by norm_num)
    (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity)
    hM₁_norm hM₂_norm hM₃_norm hM₄_norm
    (knStage_32x32_lo hM₀ w hw)
    (fun ω₀ hgt => knStage_32x32_lo hM₁ (v₁ ω₀)
      (hne_of_pos (lt_of_le_of_lt (mul_nonneg (Real.sqrt_nonneg _) (l2Norm_nonneg w)) hgt)))
    (fun p hgt => knStage_32x32_lo hM₂ (v₂ p)
      (hne_of_pos (lt_of_le_of_lt
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (l2Norm_nonneg w)) hgt)))
    (fun q hgt => knStage_32x32_lo hM₃ (v₃ q)
      (hne_of_pos (lt_of_le_of_lt
        (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)) (l2Norm_nonneg w)) hgt)))
    (knStage_32x32_hi hM₀ w)
    (fun ω₀ _ => knStage_32x32_hi hM₁ (v₁ ω₀))
    (fun p _ => knStage_32x32_hi hM₂ (v₂ p))
    (fun q _ => knStage_32x32_hi hM₃ (v₃ q))
  have hα : Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5 = 25 := by
    have hsq : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
    calc Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5 * Real.sqrt 5
        = (Real.sqrt 5 * Real.sqrt 5) * (Real.sqrt 5 * Real.sqrt 5) := by ring
      _ = 5 * 5 := by rw [hsq]
      _ = 25 := by norm_num
  have hβ : (11 : ℝ) * 11 * 11 * 11 = 14641 := by norm_num
  have hsum :
      ((2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) +
        (2 : ℝ) ^ (-(129 : ℤ))) +
      ((2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) +
        (2 : ℝ) ^ (-(129 : ℤ))) = (2 : ℝ) ^ (-(126 : ℤ)) := by norm_num
  rw [hα, hβ, hsum] at hcomp
  exact hcomp

end Talon.StructuredKaneNelson
