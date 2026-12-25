/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Talon.AsymptoticJL
import Talon.AsymptoticKN
import Talon.StructuredKaneNelson

/-!
# CLT-Free Modular Bounds for Composed Kane–Nelson Chains (0 axioms, 0 `sorry`)

Machine-checked proof of **Theorem 3.14**: for any `ℓ`-level composed Kane–Nelson Kronecker chain
`Π^{(ℓ)} = P_ℓ · (I_{m_{ℓ-1}} ⊗ P_{ℓ-1}) ⋯ (I_{m_1} ⊗ P_1)` with independent `P_t ← KN(32, 32, n_t)`,
maximum block count `m_max ≤ 2^15`, and any modulus `q > 0` (odd or even!):
1. **Completeness (`KNChain.completeness`):** for every `w : Fin d_in → ℝ`,
   `Pr[‖Π^{(ℓ)} w‖₂ > 11^ℓ · ‖w‖₂] ≤ ℓ · 2^{-129.8}`.
2. **Modular soundness (`KNChain.modq_soundness`):** for every `ℓ ≥ 1`, every
   `0 < θ ≤ q / (12000 · √m_max · 5^{ℓ/2})`, and every balanced `w ∈ [-q/2, q/2]^{d_in}`
   with `θ ≤ ‖w‖₂`,
   `Pr[‖Π^{(ℓ)} w mod q‖₂ ≤ 5^{ℓ/2} · θ] ≤ ℓ · 2^{-130.8}`.
3. **Concrete `ℓ = 2` corollary (`KNChain.two_level_128`):** for `ℓ = 2`, both completeness (at `121 · ‖w‖₂`)
   and modular soundness (at `5 · θ`) hold with error strictly below `2^{-128}`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Talon.ComposedKNModular

open Talon.KaneNelson Talon.Asymptotic Talon.AsymptoticKN Talon.StructuredKaneNelson

/-! ### 1. Exact modular congruence & balanced-range properties of `centeredMod` -/

/-- `centeredMod q z` always lies in `[-q/2, q/2]` for every `q > 0` (odd or even). -/
theorem abs_centeredMod_le_half_q {q : ℕ} (hq : 0 < q) (z : ℤ) :
    |(centeredMod q z : ℝ)| ≤ (q : ℝ) / 2 := by
  have hlo : -((q : ℤ) / 2) ≤ centeredMod q z := by
    unfold centeredMod
    exact Int.le_bmod (by omega)
  have hhi : centeredMod q z < ((q : ℤ) + 1) / 2 := by
    unfold centeredMod
    exact Int.bmod_lt (by omega)
  have h2lo : -(q : ℤ) ≤ 2 * centeredMod q z := by omega
  have h2hi : 2 * centeredMod q z ≤ (q : ℤ) := by omega
  have h2loR : -(q : ℝ) ≤ 2 * (centeredMod q z : ℝ) := by exact_mod_cast h2lo
  have h2hiR : 2 * (centeredMod q z : ℝ) ≤ (q : ℝ) := by exact_mod_cast h2hi
  rw [abs_le]
  constructor <;> linarith

/-- `centeredMod q z ≡ z [ZMOD q]`. -/
theorem centeredMod_mod_eq {q : ℕ} (z : ℤ) :
    centeredMod q z % (q : ℤ) = z % (q : ℤ) := by
  unfold centeredMod Int.bmod
  dsimp only
  split_ifs
  · exact Int.emod_emod z (q : ℤ)
  · rw [Int.sub_emod_right, Int.emod_emod]

/-- Any integer linear combination is congruent mod `q` when inputs are reduced via `centeredMod q`. -/
theorem sum_mul_centeredMod_mod_eq {ι : Type*} (s : Finset ι) (q : ℕ) (c x : ι → ℤ) :
    (∑ j ∈ s, c j * centeredMod q (x j)) % (q : ℤ) = (∑ j ∈ s, c j * x j) % (q : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hmul : (c a * centeredMod q (x a)) % (q : ℤ) = (c a * x a) % (q : ℤ) := by
      rw [Int.mul_emod, centeredMod_mod_eq, ← Int.mul_emod]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, hmul, ih, ← Int.add_emod]

/-- `centeredMod q` of a linear combination is invariant under reducing the inputs via `centeredMod q`. -/
theorem centeredMod_sum_mul_centeredMod {ι : Type*} (s : Finset ι) (q : ℕ) (c x : ι → ℤ) :
    centeredMod q (∑ j ∈ s, c j * centeredMod q (x j)) = centeredMod q (∑ j ∈ s, c j * x j) :=
  centeredMod_eq_of_mod_eq (sum_mul_centeredMod_mod_eq s q c x)

/-! ### 2. Exact numerical constant bounds (0 axioms) -/

private theorem frac_574_le_rpow :
    (574 / 1000 : ℝ) ≤ (2 : ℝ) ^ (-(8 / 10 : ℝ)) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(8 / 10 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hrhs5 : ((2 : ℝ) ^ (-(8 / 10 : ℝ))) ^ (5 : ℕ) = (2 : ℝ) ^ (-(4 : ℤ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : -(8 / 10 : ℝ) * ((5 : ℕ) : ℝ) = ((-4 : ℤ) : ℝ) := by norm_num
    rw [hexp, Real.rpow_intCast]
  have h5 : (574 / 1000 : ℝ) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ (-(8 / 10 : ℝ))) ^ (5 : ℕ) := by
    rw [hrhs5]; norm_num
  by_contra hlt
  push Not at hlt
  have hstrict := pow_lt_pow_left₀ hlt hpos.le (by norm_num : 5 ≠ 0)
  linarith

/-- Single-level Kronecker completeness error constant: `exp(-242) * (29/25)^1024 ≤ 2^{-129.8}`. -/
theorem composed_upper_const_le :
    Real.exp (-242) * (29 / 25 : ℝ) ^ 1024 ≤ (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by
  have hbase : (29 / 25 : ℝ) ^ 32 * Real.exp (-(121 / 16 : ℝ)) ≤ 6006 / 100000 := by
    have he7 : (2718281 / 1000000 : ℝ) ^ 7 < Real.exp 7 := by
      have h1 : (2718281 / 1000000 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : 7 ≠ 0)
      rw [← Real.exp_nat_mul] at h2; simpa using h2
    have he916 : (175498 / 100000 : ℝ) ≤ Real.exp (9 / 16 : ℝ) := by
      have h6 := Real.sum_le_exp_of_nonneg (x := (9 / 16 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h6
      have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      have hf3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
      have hf4 : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num
      have hf5 : ((Nat.factorial 5 : ℕ) : ℝ) = 120 := by norm_num
      rw [hf2, hf3, hf4, hf5] at h6
      linarith
    have he121 : (2718281 / 1000000 : ℝ) ^ 7 * (175498 / 100000 : ℝ) ≤ Real.exp (121 / 16 : ℝ) := by
      have hsplit : Real.exp (121 / 16 : ℝ) = Real.exp 7 * Real.exp (9 / 16 : ℝ) := by
        rw [← Real.exp_add]; congr 1; norm_num
      rw [hsplit]
      exact mul_le_mul he7.le he916 (by norm_num) (Real.exp_pos 7).le
    have hrat : (29 / 25 : ℝ) ^ 32 ≤
        (6006 / 100000 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 7 * (175498 / 100000 : ℝ)) := by norm_num
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left he121 (by norm_num : (0 : ℝ) ≤ 6006 / 100000)
    linarith
  have hpow : Real.exp (-242) * (29 / 25 : ℝ) ^ 1024 =
      ((29 / 25 : ℝ) ^ 32 * Real.exp (-(121 / 16 : ℝ))) ^ 32 := by
    rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have h1 : (32 : ℕ) * 32 = 1024 := by norm_num
    have h2 : (32 : ℕ) * -(121 / 16 : ℝ) = -242 := by norm_num
    rw [h1, h2, mul_comm]
  have hrat32 : (6006 / 100000 : ℝ) ^ 32 ≤ (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(129 : ℤ)) := by norm_num
  have hrpow_split : (2 : ℝ) ^ (-(1298 / 10 : ℝ)) =
      (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(129 : ℤ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(129 : ℤ)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; norm_num
  calc Real.exp (-242) * (29 / 25 : ℝ) ^ 1024
      = ((29 / 25 : ℝ) ^ 32 * Real.exp (-(121 / 16 : ℝ))) ^ 32 := hpow
    _ ≤ (6006 / 100000 : ℝ) ^ 32 := pow_le_pow_left₀ (by positivity) hbase 32
    _ ≤ (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(129 : ℤ)) := hrat32
    _ ≤ (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(129 : ℤ)) :=
        mul_le_mul_of_nonneg_right frac_574_le_rpow (by positivity)
    _ = (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := hrpow_split.symm

/-- Single-level Kronecker Short-regime error constant (`m_t ≤ 2^15`):
`exp(25) * (269/10000)^32 + 2048 * 2^15 * exp(-225/2) ≤ 2^{-130.8}`. -/
theorem composed_short_const_le :
    Real.exp 25 * (269 / 10000 : ℝ) ^ 32 +
      2048 * (2 ^ 15 : ℝ) * Real.exp (-(225 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
  have he25 : Real.exp 25 ≤ (2718282 / 1000000 : ℝ) ^ 25 := by
    have h1 : Real.exp 1 ≤ 2718282 / 1000000 := by have := Real.exp_one_lt_d9; linarith
    have h2 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 25
    rw [← Real.exp_nat_mul] at h2
    have h25 : ((25 : ℕ) : ℝ) * 1 = 25 := by norm_num
    rwa [h25] at h2
  have he112 : (2718281 / 1000000 : ℝ) ^ 112 * (16 / 10 : ℝ) ≤ Real.exp (225 / 2 : ℝ) := by
    have h1 : (2718281 / 1000000 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have h2 := pow_le_pow_left₀ (by norm_num) h1 112
    rw [← Real.exp_nat_mul] at h2
    have h112 : ((112 : ℕ) : ℝ) * 1 = 112 := by norm_num
    rw [h112] at h2
    have hhalf : (16 / 10 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
      have h3 := Real.sum_le_exp_of_nonneg (x := (1 / 2 : ℝ)) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h3
      have hf2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hf2] at h3; linarith
    have hsplit : Real.exp (225 / 2 : ℝ) = Real.exp 112 * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; congr 1; norm_num
    rw [hsplit]
    exact mul_le_mul h2 hhalf (by norm_num) (Real.exp_pos 112).le
  have hexp_neg : Real.exp (-(225 / 2 : ℝ)) ≤ ((2718281 / 1000000 : ℝ) ^ 112 * (16 / 10 : ℝ))⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by positivity) he112
  have hrat : (2718282 / 1000000 : ℝ) ^ 25 * (269 / 10000 : ℝ) ^ 32 +
      2048 * (2 ^ 15 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 112 * (16 / 10 : ℝ))⁻¹ ≤
      (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(130 : ℤ)) := by norm_num
  have hrpow_split : (2 : ℝ) ^ (-(1308 / 10 : ℝ)) =
      (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(130 : ℤ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(130 : ℤ)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; norm_num
  calc Real.exp 25 * (269 / 10000 : ℝ) ^ 32 + 2048 * (2 ^ 15 : ℝ) * Real.exp (-(225 / 2 : ℝ))
      ≤ (2718282 / 1000000 : ℝ) ^ 25 * (269 / 10000 : ℝ) ^ 32 +
          2048 * (2 ^ 15 : ℝ) * ((2718281 / 1000000 : ℝ) ^ 112 * (16 / 10 : ℝ))⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_right he25 (by positivity))
          (mul_le_mul_of_nonneg_left hexp_neg (by positivity))
    _ ≤ (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(130 : ℤ)) := hrat
    _ ≤ (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(130 : ℤ)) :=
        mul_le_mul_of_nonneg_right frac_574_le_rpow (by positivity)
    _ = (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := hrpow_split.symm

theorem composed_spread_const_le :
    (13 / 256 : ℝ) ^ 32 ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
  have hrat : (13 / 256 : ℝ) ^ 32 ≤ (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(130 : ℤ)) := by norm_num
  have hrpow_split : (2 : ℝ) ^ (-(1308 / 10 : ℝ)) =
      (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(130 : ℤ)) := by
    rw [← Real.rpow_intCast (2 : ℝ) (-(130 : ℤ)), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; push_cast; norm_num
  calc (13 / 256 : ℝ) ^ 32
      ≤ (574 / 1000 : ℝ) * (2 : ℝ) ^ (-(130 : ℤ)) := hrat
    _ ≤ (2 : ℝ) ^ (-(8 / 10 : ℝ)) * (2 : ℝ) ^ (-(130 : ℤ)) :=
        mul_le_mul_of_nonneg_right frac_574_le_rpow (by positivity)
    _ = (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := hrpow_split.symm

theorem composed_peaked_const_le :
    (1 / 32 : ℝ) ^ 32 ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
  calc (1 / 32 : ℝ) ^ 32
      ≤ (13 / 256 : ℝ) ^ 32 := pow_le_pow_left₀ (by norm_num) (by norm_num) 32
    _ ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := composed_spread_const_le

/-! ### 3. Single-level Kronecker completeness & modular soundness via Jensen -/

/-- Squared mod-`q` ℓ₂ norm of a Kronecker stage `(I_M ⊗ P) X`. -/
def knStageModSqNorm {Ω : Type*} {M s B n : ℕ}
    (h : Fin s → Fin n → Ω → Fin B) (σ : Fin s → Fin n → Ω → ℤ)
    (X : Fin M → Fin n → ℤ) (q : ℕ) (ω : Ω) : ℝ :=
  ∑ k : Fin M, ∑ b : Fin s, ∑ r : Fin B,
    ((centeredMod q (knBlockCoord (h b) (σ b) (X k) r ω) : ℤ) : ℝ) ^ 2

/-- Mod-`q` ℓ₂ norm of a Kronecker stage `(I_M ⊗ P) X`. -/
noncomputable def knStageModL2Norm {Ω : Type*} {M s B n : ℕ}
    (h : Fin s → Fin n → Ω → Fin B) (σ : Fin s → Fin n → Ω → ℤ)
    (X : Fin M → Fin n → ℤ) (q : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (knStageModSqNorm h σ X q ω)

/-- **Jensen convexity helper for a shared KN block across `M` parallel slices:**
For any `c : ℝ` and any `X : Fin M → Fin n → ℝ` with `matSqNorm X > 0`, if every unit vector `u`
satisfies `∫ exp(c * Y_b(u)) ≤ K`, then `Z_b(X) := (∑ k, Y_b(X k)) / ‖X‖_F²` satisfies
`∫ exp(c * Z_b(X)) ≤ K` (zero union bound over `M`!). -/
private theorem knBlock_jensen_exp_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n : ℕ}
    {h : Fin n → Ω → Fin 32} {σ : Fin n → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (X : Fin M → Fin n → ℝ) (hX : 0 < matSqNorm X) (c K : ℝ)
    (hunit : ∀ u : Fin n → ℝ, ∑ j : Fin n, u j ^ 2 = 1 →
      Integrable (fun ω => Real.exp (c * knBlockEnergy h σ u ω)) μ ∧
      ∫ ω, Real.exp (c * knBlockEnergy h σ u ω) ∂μ ≤ K) :
    let Z : Ω → ℝ := fun ω => (∑ k : Fin M, knBlockEnergy h σ (X k) ω) / matSqNorm X
    Integrable (fun ω => Real.exp (c * Z ω)) μ ∧
    ∫ ω, Real.exp (c * Z ω) ∂μ ≤ K := by
  classical
  intro Z
  let s_k : Fin M → ℝ := fun k => ∑ j : Fin n, (X k j) ^ 2
  let p_k : Fin M → ℝ := fun k => s_k k / matSqNorm X
  have hp_nn : ∀ k, 0 ≤ p_k k := fun k => div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX.le
  have hp_sum : ∑ k : Fin M, p_k k = 1 := by
    simp only [p_k, ← Finset.sum_div]; exact div_self hX.ne'
  let S : Finset (Fin M) := Finset.univ.filter (fun k => 0 < s_k k)
  have hp_sumS : ∑ k ∈ S, p_k k = 1 := by
    rw [← hp_sum]
    refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
    have hnn : 0 ≤ s_k k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h0 : s_k k = 0 := le_antisymm hk hnn
    simp [p_k, h0]
  let u_k : Fin M → Fin n → ℝ := fun k j => X k j / Real.sqrt (s_k k)
  have hu_unit : ∀ k ∈ S, ∑ j : Fin n, (u_k k j) ^ 2 = 1 := by
    intro k hk
    have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
    simp only [u_k, div_pow, ← Finset.sum_div, Real.sq_sqrt hpos.le]
    exact div_self hpos.ne'
  have hZ_eq : ∀ ω, Z ω = ∑ k ∈ S, p_k k * knBlockEnergy h σ (u_k k) ω := by
    intro ω
    dsimp only [Z]
    rw [Finset.sum_div]
    have hzero : ∀ k : Fin M, k ∉ S → knBlockEnergy h σ (X k) ω / matSqNorm X = 0 := by
      intro k hk
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have hX0 : ∀ j : Fin n, X k j = 0 := fun j => by
        have hle : (X k j) ^ 2 ≤ s_k k := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have : (X k j) ^ 2 = 0 := le_antisymm (hle.trans hk) (sq_nonneg _)
        exact sq_eq_zero_iff.mp this
      have hE0 : knBlockEnergy h σ (X k) ω = 0 := by
        unfold knBlockEnergy knBlockCoordR
        simp [hX0]
      rw [hE0, zero_div]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun k _ hk => hzero k hk)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hpos : 0 < s_k k := (Finset.mem_filter.mp hk).2
    have hsqrt_pos : 0 < Real.sqrt (s_k k) := Real.sqrt_pos.mpr hpos
    have hscale : knBlockEnergy h σ (X k) ω = s_k k * knBlockEnergy h σ (u_k k) ω := by
      unfold knBlockEnergy knBlockCoordR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hsum : (∑ j : Fin n, if h j ω = r then (σ j ω : ℝ) * X k j else 0) =
          Real.sqrt (s_k k) * ∑ j : Fin n, if h j ω = r then (σ j ω : ℝ) * u_k k j else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs
        · dsimp [u_k]; field_simp [hsqrt_pos.ne']
        · ring
      rw [hsum, mul_pow, Real.sq_sqrt hpos.le]
    rw [hscale]; dsimp only [p_k]; ring
  have hjensen : ∀ ω, Real.exp (c * Z ω) ≤
      ∑ k ∈ S, p_k k * Real.exp (c * knBlockEnergy h σ (u_k k) ω) := by
    intro ω
    rw [hZ_eq ω, Finset.mul_sum]
    have hrew : ∑ k ∈ S, c * (p_k k * knBlockEnergy h σ (u_k k) ω) =
        ∑ k ∈ S, p_k k • (c * knBlockEnergy h σ (u_k k) ω) :=
      Finset.sum_congr rfl fun k _ => by simp only [smul_eq_mul]; ring
    rw [hrew]
    simpa [smul_eq_mul] using convexOn_exp.map_sum_le (fun k _ => hp_nn k) hp_sumS
      (fun k _ => Set.mem_univ (c * knBlockEnergy h σ (u_k k) ω))
  have hZ_meas : Measurable (fun ω => Real.exp (c * Z ω)) := by
    refine Real.continuous_exp.measurable.comp (measurable_const.mul ?_)
    exact (Finset.measurable_sum Finset.univ fun k _ => measurable_knBlockEnergy hB (X k)).div_const _
  have hrhs_int : Integrable (fun ω => ∑ k ∈ S, p_k k * Real.exp (c * knBlockEnergy h σ (u_k k) ω)) μ :=
    integrable_finsetSum S fun k hk => (hunit (u_k k) (hu_unit k hk)).1.const_mul (p_k k)
  have hZ_int : Integrable (fun ω => Real.exp (c * Z ω)) μ := by
    refine Integrable.mono' hrhs_int hZ_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hjensen ω
  refine ⟨hZ_int, ?_⟩
  calc ∫ ω, Real.exp (c * Z ω) ∂μ
      ≤ ∫ ω, ∑ k ∈ S, p_k k * Real.exp (c * knBlockEnergy h σ (u_k k) ω) ∂μ :=
        integral_mono hZ_int hrhs_int hjensen
    _ = ∑ k ∈ S, p_k k * ∫ ω, Real.exp (c * knBlockEnergy h σ (u_k k) ω) ∂μ := by
        rw [integral_finsetSum S fun k hk => (hunit (u_k k) (hu_unit k hk)).1.const_mul (p_k k)]
        refine Finset.sum_congr rfl fun k _ => integral_const_mul _ _
    _ ≤ ∑ k ∈ S, p_k k * K :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hunit (u_k k) (hu_unit k hk)).2 (hp_nn k)
    _ = K := by rw [← Finset.sum_mul, hp_sumS, one_mul]

/-- **Single-level Kronecker completeness (`(I_M ⊗ P) X`, factor `11`, error `≤ 2^{-129.8}`):**
Holds for EVERY `M, n : ℕ` and EVERY `X : Fin M → Fin n → ℝ`, with zero union bound over `M`. -/
theorem knStage_upper_tail_11 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n : ℕ}
    {h : Fin 32 → Fin n → Ω → Fin 32} {σ : Fin 32 → Fin n → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (X : Fin M → Fin n → ℝ) :
    μ.real {ω | 121 * matSqNorm X < knStageEnergy h σ X ω} ≤ (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by
  rcases eq_or_lt_of_le (matSqNorm_nonneg X) with h0 | hpos
  · have hX0 : ∀ k j, X k j = 0 := fun k j => by
      have h1 : (X k j) ^ 2 ≤ ∑ j' : Fin n, (X k j') ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ j' : Fin n, (X k j') ^ 2 ≤ matSqNorm X :=
        Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      exact sq_eq_zero_iff.mp (le_antisymm (h1.trans (h2.trans h0.symm.le)) (sq_nonneg _))
    have hemp : {ω | 121 * matSqNorm X < knStageEnergy h σ X ω} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hE0 : knStageEnergy h σ X ω = 0 := by
        unfold knStageEnergy knBlockEnergy knBlockCoordR; simp [hX0]
      rw [hE0, ← h0]; norm_num
    rw [hemp, measureReal_empty]; positivity
  let Z : Fin 32 → Ω → ℝ := fun b ω =>
    (∑ k : Fin M, knBlockEnergy (h b) (σ b) (X k) ω) / matSqNorm X
  let f : Fin 32 → Ω → ℝ := fun b ω => Real.exp (2 * Z b ω)
  have hf_meas : ∀ b : Fin 32, Measurable (f b) := fun b =>
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun k _ => measurable_knBlockEnergy (hM.block b) (X k)).div_const _))
  have hf_ind : iIndepFun f μ := by
    let phi : Fin 32 → ((Fin n → Fin 32) × (Fin n → ℤ)) → ℝ := fun _ p =>
      Real.exp (2 * ((∑ k : Fin M, ∑ r : Fin 32,
        (∑ j : Fin n, if p.1 j = r then (p.2 j : ℝ) * X k j else 0) ^ 2) / matSqNorm X))
    have hcomp := hM.blocks_indep.comp phi (fun _ => Measurable.of_discrete)
    have heq : (fun b => phi b ∘ fun ω => (fun j => h b j ω, fun j => σ b j ω)) = f := by
      funext b ω; rfl
    rwa [heq] at hcomp
  have hf_le : ∀ b : Fin 32, ∫ ω, f b ω ∂μ ≤ (29 / 25 : ℝ) ^ 32 := fun b =>
    (knBlock_jensen_exp_le (hM.block b) X hpos 2 ((29 / 25 : ℝ) ^ 32)
      (fun u hu => (hM.block b).exp_two_energy_integrable_and_le_32 u hu)).2
  have hprod_int : Integrable (fun ω => ∏ b : Fin 32, f b ω) μ := by
    let U : ℝ := ∑ k : Fin M, 32 * (∑ j : Fin n, |X k j|) ^ 2
    let C_blk : ℝ := Real.exp (2 * (U / matSqNorm X))
    refine Integrable.of_bound (Finset.measurable_prod _ fun b _ => hf_meas b).aestronglyMeasurable
      (C_blk ^ 32) ?_
    have hae_all : ∀ᵐ ω ∂μ, ∀ (b : Fin 32) (j : Fin n), σ b j ω = -1 ∨ σ b j ω = 1 :=
      ae_all_iff.mpr fun b => ae_all_iff.mpr fun j => ((hM.block b).sign_rad j).mem
    filter_upwards [hae_all] with ω hω
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    have hblk_le : ∀ b : Fin 32, f b ω ≤ C_blk := by
      intro b
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hpos.le) (by norm_num))
      refine Finset.sum_le_sum fun k _ => ?_
      unfold knBlockEnergy knBlockCoordR
      have hcoord : ∀ r : Fin 32,
          (∑ j : Fin n, if h b j ω = r then (σ b j ω : ℝ) * X k j else 0) ^ 2 ≤ (∑ j : Fin n, |X k j|) ^ 2 := by
        intro r
        have habs : |∑ j : Fin n, if h b j ω = r then (σ b j ω : ℝ) * X k j else 0| ≤ ∑ j : Fin n, |X k j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          by_cases hhr : h b j ω = r
          · simp only [hhr, ↓reduceIte, abs_mul]
            have hsig1 : |(σ b j ω : ℝ)| = 1 := by rcases hω b j with h1 | h1 <;> rw [h1] <;> simp
            rw [hsig1, one_mul]
          · simp [hhr]
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      calc ∑ r : Fin 32, (∑ j : Fin n, if h b j ω = r then (σ b j ω : ℝ) * X k j else 0) ^ 2
          ≤ ∑ _r : Fin 32, (∑ j : Fin n, |X k j|) ^ 2 := Finset.sum_le_sum fun r _ => hcoord r
        _ = 32 * (∑ j : Fin n, |X k j|) ^ 2 := by simp
    calc ∏ b : Fin 32, f b ω
        ≤ ∏ _b : Fin 32, C_blk := Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun b _ => hblk_le b
      _ = C_blk ^ 32 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hprod_le : ∫ ω, (∏ b : Fin 32, f b ω) ∂μ ≤ (29 / 25 : ℝ) ^ 1024 := by
    rw [hf_ind.integral_fun_prod_eq_prod_integral (fun b => (hf_meas b).aestronglyMeasurable)]
    calc ∏ b : Fin 32, ∫ ω, f b ω ∂μ
        ≤ ∏ _b : Fin 32, (29 / 25 : ℝ) ^ 32 :=
          Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun b _ => hf_le b
      _ = ((29 / 25 : ℝ) ^ 32) ^ 32 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = (29 / 25 : ℝ) ^ 1024 := by rw [← pow_mul]
  have hsub : {ω | 121 * matSqNorm X < knStageEnergy h σ X ω} ⊆
      {ω | Real.exp 242 ≤ ∏ b : Fin 32, f b ω} := by
    intro ω hω
    change Real.exp 242 ≤ ∏ b : Fin 32, Real.exp (2 * Z b ω)
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hsumZ : ∑ b : Fin 32, Z b ω = knStageEnergy h σ X ω / matSqNorm X := by
      simp only [Z, ← Finset.sum_div]; unfold knStageEnergy; rw [Finset.sum_comm]
    rw [hsumZ]
    have hgt : 121 < knStageEnergy h σ X ω / matSqNorm X := (lt_div_iff₀ hpos).mpr hω
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp 242)
  have hpos242 : 0 < Real.exp 242 := Real.exp_pos 242
  have hdiv : μ.real {ω | 121 * matSqNorm X < knStageEnergy h σ X ω} ≤
      Real.exp (-242) * (29 / 25 : ℝ) ^ 1024 := by
    rw [Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀' hpos242]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos242.le).trans (hmarkov.trans hprod_le)
  exact hdiv.trans composed_upper_const_le

/-- Isolated Spread per-block Fejér bound (`≤ 13 / 256`) for `knStage_modq_soundness`. -/
private theorem knStage_spread_perBlock_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n L q : ℕ} (hM_pos : 0 < M) (hL_pos : 0 < L) (hq : 0 < q)
    {h : Fin n → Ω → Fin 32} {σ : Fin n → Ω → ℤ} (hB : IsKNBlock h σ μ)
    (x : Fin n → ℤ) {θ_curr : ℝ} (hθc_pos : 0 < θ_curr)
    (hL_ge : 512 * Real.sqrt (M : ℝ) ≤ (L : ℝ))
    (h4L_bound : 4 * Real.sqrt 32 * (L : ℝ) * θ_curr < (q : ℝ))
    (hpeaked : ∀ j : Fin n, |(x j : ℝ)| < (q : ℝ) / (4 * (L : ℝ)))
    (hk0 : (q : ℝ) ^ 2 / (900 * (M : ℝ)) ≤ sqNorm x) :
    μ.real {ω | knBlockModL2Norm h σ x q ω ≤ θ_curr} ≤ 13 / 256 := by
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr_pos
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hM_pos)
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw_inf : ∀ j : Fin n, 2 * Real.pi * (L : ℝ) * |(x j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
    intro j
    have h1 : |(x j : ℝ)| * (4 * (L : ℝ)) < (q : ℝ) := (lt_div_iff₀ (by positivity)).mp (hpeaked j)
    rw [div_le_iff₀ hqpos]; nlinarith [h1, Real.pi_pos]
  have hsmall : Real.pi * (L : ℝ) * (Real.sqrt 32 * θ_curr) / (q : ℝ) < Real.pi / 2 := by
    rw [div_lt_iff₀ hqpos]; nlinarith [h4L_bound, Real.pi_pos]
  have hfejer := knBlock_fejer_bound_sharp hL_pos hq hB x hθc_pos.le hw_inf hsmall
  have hcos_ge : (1 / 2 : ℝ) ≤ Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * θ_curr) / (q : ℝ)) ^ 2 := by
    have harg_le : Real.pi * (L : ℝ) * (Real.sqrt 32 * θ_curr) / (q : ℝ) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ hqpos]; nlinarith [h4L_bound, Real.pi_pos]
    have hcos1 := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by linarith [Real.pi_pos]) harg_le
    rw [Real.cos_pi_div_four] at hcos1
    have hsq := mul_self_le_mul_self (by positivity) hcos1
    rw [← sq, ← sq, div_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  have hsum_le : ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm x / (q : ℝ) ^ 2)) ≤
      (1 / 2 : ℝ) * (30 * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi)) := by
    have ha_pos : 0 < 2 * Real.pi ^ 2 / (900 * (M : ℝ)) := by positivity
    have hmono : ∑ u ∈ Finset.Ico 1 L,
          Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm x / (q : ℝ) ^ 2)) ≤
        ∑ u ∈ Finset.Ico 1 L, Real.exp (-(2 * Real.pi ^ 2 / (900 * (M : ℝ)) * (u : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun u _ => Real.exp_le_exp.mpr ?_
      have hstep : 2 * Real.pi ^ 2 / (900 * (M : ℝ)) * (u : ℝ) ^ 2 ≤
          2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm x / (q : ℝ) ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hqpos)]
        have h1 := mul_le_mul_of_nonneg_left hk0 (by positivity : 0 ≤ 2 * Real.pi ^ 2 * (u : ℝ) ^ 2)
        have h2 : 2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * ((q : ℝ) ^ 2 / (900 * (M : ℝ))) =
            2 * Real.pi ^ 2 / (900 * (M : ℝ)) * (u : ℝ) ^ 2 * (q : ℝ) ^ 2 := by ring
        linarith
      linarith
    have hg := fejer_gaussian_sum_le ha_pos L
    have hrad : Real.sqrt (Real.pi / (2 * Real.pi ^ 2 / (900 * (M : ℝ)))) =
        30 * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) := by
      have h1 : Real.pi / (2 * Real.pi ^ 2 / (900 * (M : ℝ))) = 900 * (M : ℝ) / (2 * Real.pi) := by
        field_simp [Real.pi_pos.ne', hMr_pos.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
      have h900 : Real.sqrt 900 = 30 := by
        rw [show (900 : ℝ) = 30 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [h900]
    rw [hrad] at hg
    exact hmono.trans hg
  have hsqrt2pi : (25 / 10 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; nlinarith
  have hnum_le : 1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm x / (q : ℝ) ^ 2)) ≤
      13 * Real.sqrt (M : ℝ) := by
    have hdiv : 30 * Real.sqrt (M : ℝ) / Real.sqrt (2 * Real.pi) <
        30 * Real.sqrt (M : ℝ) / (25 / 10 : ℝ) :=
      div_lt_div_of_pos_left (by positivity) (by norm_num) hsqrt2pi
    linarith [hsum_le, hdiv, hsqrtM_ge1]
  have hden_ge : 256 * Real.sqrt (M : ℝ) ≤
      (L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * θ_curr) / (q : ℝ)) ^ 2 := by
    nlinarith [hL_ge, hcos_ge, hsqrtM_pos]
  have hfin : (1 + 2 * ∑ u ∈ Finset.Ico 1 L,
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm x / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (Real.pi * (L : ℝ) * (Real.sqrt 32 * θ_curr) / (q : ℝ)) ^ 2) ≤ 13 / 256 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [hnum_le, hden_ge]
  exact hfejer.trans hfin

/-- Isolated Short-regime lower-tail bound via Jensen on `exp(-5 Z_b)` for `knStage_modq_soundness`. -/
private theorem knStage_lower_tail_jensen {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n : ℕ}
    {h : Fin 32 → Fin n → Ω → Fin 32} {σ : Fin 32 → Fin n → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (XR : Fin M → Fin n → ℝ) (hX_pos : 0 < matSqNorm XR) :
    μ.real {ω | knStageEnergy h σ XR ω ≤ 5 * matSqNorm XR} ≤
      Real.exp 25 * (269 / 10000 : ℝ) ^ 32 := by
  let Z : Fin 32 → Ω → ℝ := fun b ω =>
    (∑ k : Fin M, knBlockEnergy (h b) (σ b) (XR k) ω) / matSqNorm XR
  let f : Fin 32 → Ω → ℝ := fun b ω => Real.exp (-5 * Z b ω)
  have hf_meas : ∀ b : Fin 32, Measurable (f b) := fun b =>
    Real.continuous_exp.measurable.comp (measurable_const.mul
      ((Finset.measurable_sum Finset.univ fun k _ => measurable_knBlockEnergy (hM.block b) (XR k)).div_const _))
  have hf_ind : iIndepFun f μ := by
    let phi : Fin 32 → ((Fin n → Fin 32) × (Fin n → ℤ)) → ℝ := fun _ p =>
      Real.exp (-5 * ((∑ k : Fin M, ∑ r : Fin 32,
        (∑ j : Fin n, if p.1 j = r then (p.2 j : ℝ) * XR k j else 0) ^ 2) / matSqNorm XR))
    have hcomp := hM.blocks_indep.comp phi (fun _ => Measurable.of_discrete)
    have heq : (fun b => phi b ∘ fun ω => (fun j => h b j ω, fun j => σ b j ω)) = f := by
      funext b ω; rfl
    rwa [heq] at hcomp
  have hf_le : ∀ b : Fin 32, ∫ ω, f b ω ∂μ ≤ 269 / 10000 := fun b => by
    refine (knBlock_jensen_exp_le (hM.block b) XR hX_pos (-5) (269 / 10000) fun u hu => ?_).2
    have hint : Integrable (fun ω => Real.exp (-5 * knBlockEnergy (h b) (σ b) u ω)) μ := by
      refine Integrable.of_bound
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_knBlockEnergy (hM.block b) u))).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ knBlockEnergy (h b) (σ b) u ω := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith)
    exact ⟨hint, (hM.block b).exp_neg_five_integral_le_32 u hu⟩
  have hprod_int : Integrable (fun ω => ∏ b : Fin 32, f b ω) μ := by
    refine Integrable.of_bound (Finset.measurable_prod _ fun b _ => hf_meas b).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)]
    exact Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun b _ =>
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤ Z b ω := div_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hX_pos.le
        linarith)
  have hprod_le : ∫ ω, (∏ b : Fin 32, f b ω) ∂μ ≤ (269 / 10000 : ℝ) ^ 32 := by
    rw [hf_ind.integral_fun_prod_eq_prod_integral (fun b => (hf_meas b).aestronglyMeasurable)]
    calc ∏ b : Fin 32, ∫ ω, f b ω ∂μ
        ≤ ∏ _b : Fin 32, (269 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun b _ => hf_le b
      _ = (269 / 10000 : ℝ) ^ 32 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsub : {ω | knStageEnergy h σ XR ω ≤ 5 * matSqNorm XR} ⊆
      {ω | Real.exp (-25) ≤ ∏ b : Fin 32, f b ω} := by
    intro ω hω
    change Real.exp (-25) ≤ ∏ b : Fin 32, Real.exp (-5 * Z b ω)
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.mpr
    have hsumZ : ∑ b : Fin 32, Z b ω = knStageEnergy h σ XR ω / matSqNorm XR := by
      simp only [Z, ← Finset.sum_div]; unfold knStageEnergy; rw [Finset.sum_comm]
    rw [hsumZ]
    have hle : knStageEnergy h σ XR ω / matSqNorm XR ≤ 5 := (div_le_iff₀ hX_pos).mpr hω
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    hprod_int (Real.exp (-25))
  have hpos25 : 0 < Real.exp (-25) := Real.exp_pos (-25)
  have hdiv : μ.real {ω | knStageEnergy h σ XR ω ≤ 5 * matSqNorm XR} ≤
      (269 / 10000 : ℝ) ^ 32 / Real.exp (-25) := by
    rw [le_div_iff₀' hpos25]
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hpos25.le).trans (hmarkov.trans hprod_le)
  have hrew : (269 / 10000 : ℝ) ^ 32 / Real.exp (-25) = Real.exp 25 * (269 / 10000 : ℝ) ^ 32 := by
    rw [Real.exp_neg, div_inv_eq_mul, mul_comm]
  rwa [hrew] at hdiv

/-- **Single-level Kronecker modular soundness (`(I_M ⊗ P) X mod q`, error `≤ 2^{-130.8}`):**
Valid for EVERY `1 ≤ M ≤ 2^15`, EVERY `q > 0` (odd or even!), EVERY `θ > 0` with
`√5 · θ ≤ q / (12000 · √M)`, and EVERY balanced `X ∈ [-q/2, q/2]^{M × n}` with `θ² ≤ ‖X‖_F²`. -/
theorem knStage_modq_soundness {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M n q : ℕ} (hM_pos : 0 < M) (hM_le : M ≤ 2 ^ 15) (hq : 0 < q)
    {h : Fin 32 → Fin n → Ω → Fin 32} {σ : Fin 32 → Fin n → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (X : Fin M → Fin n → ℤ) {θ : ℝ} (hθ : 0 < θ)
    (hθq : Real.sqrt 5 * θ ≤ (q : ℝ) / (12000 * Real.sqrt (M : ℝ)))
    (hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2)
    (hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ))) :
    μ.real {ω | knStageModL2Norm h σ X q ω ≤ Real.sqrt 5 * θ} ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
  have hMr_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hsqrtM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMr_pos
  have hsqrtM_ge1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hM_pos)
  let θ_curr : ℝ := Real.sqrt 5 * θ
  have hθc_pos : 0 < θ_curr := by positivity
  let L : ℕ := Int.toNat (Int.ceil (512 * Real.sqrt (M : ℝ)))
  have hL_ge : 512 * Real.sqrt (M : ℝ) ≤ (L : ℝ) := by
    have h1 : 512 * Real.sqrt (M : ℝ) ≤ (Int.ceil (512 * Real.sqrt (M : ℝ)) : ℝ) := Int.le_ceil _
    have hnn : 0 ≤ Int.ceil (512 * Real.sqrt (M : ℝ)) := Int.ceil_nonneg (by positivity)
    have h2 : (Int.ceil (512 * Real.sqrt (M : ℝ)) : ℝ) = (L : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    linarith
  have hL_lt : (L : ℝ) < 512 * Real.sqrt (M : ℝ) + 1 := by
    have h1 := Int.ceil_lt_add_one (512 * Real.sqrt (M : ℝ))
    have hnn : 0 ≤ Int.ceil (512 * Real.sqrt (M : ℝ)) := Int.ceil_nonneg (by positivity)
    have h2 : (Int.ceil (512 * Real.sqrt (M : ℝ)) : ℝ) = (L : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hnn).symm
    linarith
  have hL_pos : 0 < L := by
    have : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le (by positivity) hL_ge
    exact_mod_cast this
  have h4L_bound : 4 * Real.sqrt 32 * (L : ℝ) * θ_curr < (q : ℝ) := by
    have hL_le : (L : ℝ) < 513 * Real.sqrt (M : ℝ) := by linarith
    have hsqrt32_lt : Real.sqrt 32 < 566 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hθ_mul : θ_curr * (12000 * Real.sqrt (M : ℝ)) ≤ (q : ℝ) := by
      rwa [le_div_iff₀ (by positivity)] at hθq
    have h1 : 4 * Real.sqrt 32 * (L : ℝ) < 4 * (566 / 100 : ℝ) * (513 * Real.sqrt (M : ℝ)) := by
      have ha : 4 * Real.sqrt 32 < 4 * (566 / 100 : ℝ) := by linarith
      nlinarith [ha, hL_le, hL_ge, hsqrtM_pos, Real.sqrt_nonneg 32]
    nlinarith [h1, hθ_mul, hθc_pos, hsqrtM_pos]
  let Tblk : Fin 32 → Set (Fin 32 → ℤ) := fun _ => {v | l2Norm (fun r => centeredMod q (v r)) ≤ θ_curr}
  have hslice_sub : ∀ k0 : Fin M,
      {ω | knStageModL2Norm h σ X q ω ≤ θ_curr} ⊆
        {ω | ∀ b : Fin 32, knBlockVec (h b) (σ b) (X k0) ω ∈ Tblk b} := by
    intro k0 ω hω b
    have h1 : sqNorm (fun r => centeredMod q (knBlockCoord (h b) (σ b) (X k0) r ω)) ≤
        ∑ b' : Fin 32, sqNorm (fun r => centeredMod q (knBlockCoord (h b') (σ b') (X k0) r ω)) :=
      Finset.single_le_sum
        (f := fun b' : Fin 32 => sqNorm (fun r => centeredMod q (knBlockCoord (h b') (σ b') (X k0) r ω)))
        (fun _ _ => sqNorm_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b' : Fin 32, sqNorm (fun r => centeredMod q (knBlockCoord (h b') (σ b') (X k0) r ω)) ≤
        knStageModSqNorm h σ X q ω :=
      Finset.single_le_sum
        (f := fun k : Fin M => ∑ b' : Fin 32, ∑ r : Fin 32,
          ((centeredMod q (knBlockCoord (h b') (σ b') (X k) r ω) : ℤ) : ℝ) ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ k0)
    exact (Real.sqrt_le_sqrt (h1.trans h2)).trans hω
  by_cases hpeaked : ∃ (k0 : Fin M) (j0 : Fin n), (q : ℝ) / (4 * (L : ℝ)) ≤ |(X k0 j0 : ℝ)|
  · -- Regime 1 (Peaked): `≤ (1 / 32)^32 = 2^{-160} ≤ 2^{-130.8}`.
    obtain ⟨k0, j0, hj0⟩ := hpeaked
    have h2θ_lt : 2 * θ_curr < |(X k0 j0 : ℝ)| := by
      have hsqrt32_gt2 : (2 : ℝ) < Real.sqrt 32 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hmul : 0 < 4 * (L : ℝ) * θ_curr := by positivity
      have h8L : 8 * (L : ℝ) * θ_curr < (q : ℝ) := by
        have : 8 * (L : ℝ) * θ_curr < 4 * Real.sqrt 32 * (L : ℝ) * θ_curr := by
          nlinarith [hsqrt32_gt2, hmul]
        linarith
      have h1 : 2 * θ_curr < (q : ℝ) / (4 * (L : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      linarith
    have hprod := knMatrix_iInter_blocks_le h σ (X k0) (hM.iIndepFun_blockVec (X k0)) (T := Tblk)
      (p := 1 / 32) (fun b => knBlock_peaked_perBlock_le hq (hM.block b) (X k0) j0 (hX_bal k0 j0) h2θ_lt)
    exact ((measureReal_mono (hslice_sub k0)).trans hprod).trans composed_peaked_const_le
  · push Not at hpeaked
    by_cases hspread : ((q : ℝ) / 30) ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ))
    · -- Regime 2 (Spread): average slice has `sqNorm ≥ q² / (900 M)`, Fejér gives `(13/256)^32 ≤ 2^{-130.8}`.
      have hex_k0 : ∃ k0 : Fin M, (q : ℝ) ^ 2 / (900 * (M : ℝ)) ≤ sqNorm (X k0) := by
        by_contra hall
        push Not at hall
        have hsum_lt : matSqNorm (fun k j => (X k j : ℝ)) < (q : ℝ) ^ 2 / 900 := by
          have h1 : matSqNorm (fun k j => (X k j : ℝ)) = ∑ k : Fin M, sqNorm (X k) := rfl
          rw [h1]
          calc ∑ k : Fin M, sqNorm (X k)
              < ∑ _k : Fin M, (q : ℝ) ^ 2 / (900 * (M : ℝ)) :=
                Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hM_pos))
                  fun k _ => hall k
            _ = (M : ℝ) * ((q : ℝ) ^ 2 / (900 * (M : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
            _ = (q : ℝ) ^ 2 / 900 := by field_simp [hMr_pos.ne']
        have hsq30 : ((q : ℝ) / 30) ^ 2 = (q : ℝ) ^ 2 / 900 := by ring
        linarith
      obtain ⟨k0, hk0⟩ := hex_k0
      have hprod := knMatrix_iInter_blocks_le h σ (X k0) (hM.iIndepFun_blockVec (X k0)) (T := Tblk)
        (p := 13 / 256) (fun b =>
          knStage_spread_perBlock_le hM_pos hL_pos hq (hM.block b) (X k0) hθc_pos hL_ge h4L_bound (hpeaked k0) hk0)
      exact ((measureReal_mono (hslice_sub k0)).trans hprod).trans composed_spread_const_le
    · -- Regime 3 (Short: `matSqNorm X < (q / 30)²`): no-wrap union bound + Jensen on `exp(-5 Z_b)`.
      push Not at hspread
      let XR : Fin M → Fin n → ℝ := fun k j => (X k j : ℝ)
      have hX_pos : 0 < matSqNorm XR := lt_of_lt_of_le (sq_pos_of_pos hθ) hX_long
      let E_wrap : Set Ω := {ω | ∃ (k : Fin M) (b : Fin 32) (r : Fin 32),
        (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|}
      let E_lo : Set Ω := {ω | knStageEnergy h σ XR ω ≤ 5 * matSqNorm XR}
      have hcov : {ω | knStageModL2Norm h σ X q ω ≤ θ_curr} ⊆ E_lo ∪ E_wrap := by
        intro ω hω
        by_cases hwrap : ω ∈ E_wrap
        · exact Or.inr hwrap
        · left
          simp only [E_wrap, Set.mem_setOf_eq, not_exists, not_le] at hwrap
          have heq : knStageModSqNorm h σ X q ω = knStageEnergy h σ XR ω := by
            unfold knStageModSqNorm knStageEnergy knBlockEnergy
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun r _ => ?_
            rw [centeredMod_eq_self_of_abs_lt hq (hwrap k b r), ← knBlockCoordR_intCast]
          have hsq : knStageModSqNorm h σ X q ω ≤ θ_curr ^ 2 := by
            have h1 : knStageModL2Norm h σ X q ω ≤ θ_curr := hω
            have hnn : 0 ≤ knStageModL2Norm h σ X q ω := Real.sqrt_nonneg _
            have h2 : (knStageModL2Norm h σ X q ω) ^ 2 ≤ θ_curr ^ 2 := by nlinarith
            have hsq_nn : 0 ≤ knStageModSqNorm h σ X q ω :=
              Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
            rwa [knStageModL2Norm, Real.sq_sqrt hsq_nn] at h2
          have hθc_sq : θ_curr ^ 2 = 5 * θ ^ 2 := by
            dsimp only [θ_curr]; rw [mul_pow, Real.sq_sqrt (by norm_num)]
          change knStageEnergy h σ XR ω ≤ 5 * matSqNorm XR
          linarith [hX_long, heq, hsq, hθc_sq]
      have hwrap_prob : μ.real E_wrap ≤ 2048 * (2 ^ 15 : ℝ) * Real.exp (-(225 / 2 : ℝ)) := by
        have hunion : E_wrap = ⋃ k : Fin M, {ω | ∃ (b : Fin 32) (r : Fin 32),
            (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|} := by
          ext ω; simp [E_wrap]
        rw [hunion]
        have hper_k : ∀ k : Fin M,
            μ.real {ω | ∃ (b : Fin 32) (r : Fin 32),
              (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|} ≤
            2048 * Real.exp (-(225 / 2 : ℝ)) := by
          intro k
          have hraw := hM.prob_exists_coord_ge_le (X k) (ε := (q : ℝ) / 2) (by positivity)
          rcases eq_or_lt_of_le (sqNorm_nonneg (X k)) with hsk0 | hsk_pos
          · have hXk0 : ∀ j : Fin n, X k j = 0 := fun j => by
              have hle : ((X k j : ℤ) : ℝ) ^ 2 ≤ sqNorm (X k) := by
                unfold sqNorm
                exact Finset.single_le_sum (f := fun j' : Fin n => ((X k j' : ℤ) : ℝ) ^ 2)
                  (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
              have : ((X k j : ℤ) : ℝ) = 0 :=
                sq_eq_zero_iff.mp (le_antisymm (hle.trans hsk0.symm.le) (sq_nonneg _))
              exact_mod_cast this
            have hemp : {ω | ∃ (b : Fin 32) (r : Fin 32),
                (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|} = ∅ := by
              ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_le]
              intro b r
              have : knBlockCoord (h b) (σ b) (X k) r ω = 0 := by unfold knBlockCoord; simp [hXk0]
              rw [this]; simp; positivity
            rw [hemp, measureReal_empty]; positivity
          · have hsk_lt : sqNorm (X k) < (q : ℝ) ^ 2 / 900 := by
              have hle : sqNorm (X k) ≤ matSqNorm XR := by
                unfold sqNorm matSqNorm XR
                exact Finset.single_le_sum (f := fun k' : Fin M => ∑ j : Fin n, ((X k' j : ℤ) : ℝ) ^ 2)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ k)
              have hsq30 : ((q : ℝ) / 30) ^ 2 = (q : ℝ) ^ 2 / 900 := by ring
              linarith
            have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) ≤
                Real.exp (-(225 / 2 : ℝ)) := by
              apply Real.exp_le_exp.mpr
              have h1 : (225 / 2 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) := by
                rw [le_div_iff₀ (by positivity)]; linarith
              have hrew : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k)) =
                  -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) := by ring
              rw [hrew]; linarith
            calc μ.real {ω | ∃ (b : Fin 32) (r : Fin 32),
                    (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|}
                ≤ 2 * ((32 : ℝ) * (32 : ℝ)) * Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) := hraw
              _ = 2048 * Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm (X k))) := by ring
              _ ≤ 2048 * Real.exp (-(225 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hexp_le (by norm_num)
        calc μ.real (⋃ k : Fin M, {ω | ∃ (b : Fin 32) (r : Fin 32),
                (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|})
            ≤ ∑ k : Fin M, μ.real {ω | ∃ (b : Fin 32) (r : Fin 32),
                (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) (X k) r ω : ℝ)|} :=
              measureReal_iUnion_fintype_le _
          _ ≤ ∑ _k : Fin M, (2048 * Real.exp (-(225 / 2 : ℝ))) := Finset.sum_le_sum fun k _ => hper_k k
          _ = (M : ℝ) * (2048 * Real.exp (-(225 / 2 : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 ^ 15 : ℝ) * (2048 * Real.exp (-(225 / 2 : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hM_le
          _ = 2048 * (2 ^ 15 : ℝ) * Real.exp (-(225 / 2 : ℝ)) := by ring
      have hlo_prob := knStage_lower_tail_jensen hM XR hX_pos
      calc μ.real {ω | knStageModL2Norm h σ X q ω ≤ θ_curr}
          ≤ μ.real E_lo + μ.real E_wrap := (measureReal_mono hcov).trans (measureReal_union_le _ _)
        _ ≤ Real.exp 25 * (269 / 10000 : ℝ) ^ 32 +
            2048 * (2 ^ 15 : ℝ) * Real.exp (-(225 / 2 : ℝ)) := add_le_add hlo_prob hwrap_prob
        _ ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := composed_short_const_le

/-! ### 4. Fixed-threshold Tonelli union bound & general `ℓ`-level `KNChain` induction (Theorem 3.14) -/

/-- Fixed-threshold two-stage Tonelli union bound for modular soundness composition. -/
theorem prod_fixed_lower_tail_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Ω₁ → ℝ} {E₂ : Ω₁ × Ω₂ → ℝ} {t₁ t₂ ε₁ ε₂ : ℝ} (hε₂ : 0 ≤ ε₂)
    (hE₁_meas : Measurable E₁) (hE₂_meas : Measurable E₂)
    (h1 : μ₁.real {ω₁ | E₁ ω₁ ≤ t₁} ≤ ε₁)
    (h2 : ∀ ω₁, t₁ < E₁ ω₁ → μ₂.real {ω₂ | E₂ (ω₁, ω₂) ≤ t₂} ≤ ε₂) :
    (μ₁.prod μ₂).real {p | E₂ p ≤ t₂} ≤ ε₁ + ε₂ := by
  let S₁ : Set (Ω₁ × Ω₂) := {p | E₁ p.1 ≤ t₁}
  let S₂ : Set (Ω₁ × Ω₂) := {p | t₁ < E₁ p.1 ∧ E₂ p ≤ t₂}
  have hsub : {p : Ω₁ × Ω₂ | E₂ p ≤ t₂} ⊆ S₁ ∪ S₂ := by
    intro p hp
    by_cases hle : E₁ p.1 ≤ t₁
    · exact Or.inl hle
    · exact Or.inr ⟨not_le.mp hle, hp⟩
  have hS₁_meas : μ₁.prod μ₂ S₁ = μ₁ {ω₁ | E₁ ω₁ ≤ t₁} := by
    have heq : S₁ = {ω₁ | E₁ ω₁ ≤ t₁} ×ˢ (Set.univ : Set Ω₂) := by ext p; simp [S₁]
    rw [heq, Measure.prod_prod, measure_univ, mul_one]
  have hS₁_real : (μ₁.prod μ₂).real S₁ ≤ ε₁ := by
    rw [measureReal_def, hS₁_meas, ← measureReal_def]; exact h1
  have hS₂_ms : MeasurableSet S₂ :=
    (measurableSet_lt measurable_const (hE₁_meas.comp measurable_fst)).inter
      (measurableSet_le hE₂_meas measurable_const)
  have hS₂_enn : μ₁.prod μ₂ S₂ ≤ ENNReal.ofReal ε₂ := by
    rw [Measure.prod_apply hS₂_ms]
    have hslice : ∀ ω₁ : Ω₁, μ₂ (Prod.mk ω₁ ⁻¹' S₂) ≤ ENNReal.ofReal ε₂ := by
      intro ω₁
      by_cases hgt : t₁ < E₁ ω₁
      · have hpre : Prod.mk ω₁ ⁻¹' S₂ = {ω₂ | E₂ (ω₁, ω₂) ≤ t₂} := by ext ω₂; simp [S₂, hgt]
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
  calc (μ₁.prod μ₂).real {p | E₂ p ≤ t₂}
      ≤ (μ₁.prod μ₂).real (S₁ ∪ S₂) := measureReal_mono hsub
    _ ≤ (μ₁.prod μ₂).real S₁ + (μ₁.prod μ₂).real S₂ := measureReal_union_le S₁ S₂
    _ ≤ ε₁ + ε₂ := add_le_add hS₁_real hS₂_real

/-- Inductive specification of an `ℓ`-level composed Kane–Nelson Kronecker chain
`Π^{(ℓ)} = P_ℓ · (I_{m_{ℓ-1}} ⊗ P_{ℓ-1}) ⋯ (I_{m_1} ⊗ P_1)` with independent `KN(32, 32, n_t)`
stages and block counts bounded by `m_max ≤ 2^15`. -/
inductive KNChain (m_max : ℕ) : ℕ → ℕ → ℕ → Type 1 where
  | nil (d : ℕ) : KNChain m_max 0 d d
  | cons {ℓ M n d_next d_out : ℕ}
      (hM_pos : 0 < M) (hM_le : M ≤ m_max)
      (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (hμ : @IsProbabilityMeasure Ω mΩ μ)
      (h : Fin 32 → Fin n → Ω → Fin 32) (σ : Fin 32 → Fin n → Ω → ℤ)
      (hKN : @IsKNMatrix Ω mΩ 32 32 n h σ μ)
      (reindex : (Fin M × Fin 32 × Fin 32) ≃ Fin d_next)
      (rest : KNChain m_max ℓ d_next d_out) :
      KNChain m_max (ℓ + 1) (M * n) d_out

/-- Sample space of a composed Kane–Nelson chain. -/
def KNChain.Space {m_max ℓ d_in d_out : ℕ} : KNChain m_max ℓ d_in d_out → Type
  | .nil _ => Unit
  | .cons _ _ Ω _ _ _ _ _ _ _ rest => Ω × rest.Space

/-- Measurable space instance for a composed Kane–Nelson chain (definitional by recursion). -/
@[reducible]
def KNChain.mSpace {m_max ℓ d_in d_out : ℕ} : (C : KNChain m_max ℓ d_in d_out) → MeasurableSpace C.Space
  | .nil _ => inferInstanceAs (MeasurableSpace Unit)
  | .cons _ _ Ω mΩ _ _ _ _ _ _ rest => @Prod.instMeasurableSpace Ω rest.Space mΩ rest.mSpace

attribute [instance] KNChain.mSpace

/-- Joint product probability measure across all `ℓ` independent levels of a `KNChain`. -/
noncomputable def KNChain.measure {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) → Measure C.Space
  | .nil _ => Measure.dirac ()
  | .cons _ _ Ω mΩ μ _ _ _ _ _ rest =>
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace rest.Space := rest.mSpace
    μ.prod rest.measure

instance KNChain.instIsProbabilityMeasure {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) → IsProbabilityMeasure C.measure
  | .nil _ => inferInstanceAs (IsProbabilityMeasure (Measure.dirac ()))
  | .cons _ _ Ω mΩ μ hμ _ _ _ _ rest =>
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    letI : MeasurableSpace rest.Space := rest.mSpace
    letI : IsProbabilityMeasure rest.measure := rest.instIsProbabilityMeasure
    Measure.prod.instIsProbabilityMeasure μ rest.measure

/-- Apply a composed Kane–Nelson chain over `ℝ`. -/
def KNChain.applyR {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) → C.Space → (Fin d_in → ℝ) → (Fin d_out → ℝ)
  | .nil _, _, w => w
  | .cons _ _ _ _ _ _ h σ _ reindex rest, ω, w =>
    let X : Fin _ → Fin _ → ℝ := fun k j => w (finProdFinEquiv (k, j))
    let v : Fin _ → ℝ := fun idx =>
      let p := reindex.symm idx
      knBlockCoordR (h p.2.1) (σ p.2.1) (X p.1) p.2.2 ω.1
    rest.applyR ω.2 v

/-- Apply a composed Kane–Nelson chain over `ℤ`. -/
def KNChain.applyZ {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) → C.Space → (Fin d_in → ℤ) → (Fin d_out → ℤ)
  | .nil _, _, w => w
  | .cons _ _ _ _ _ _ h σ _ reindex rest, ω, w =>
    let X : Fin _ → Fin _ → ℤ := fun k j => w (finProdFinEquiv (k, j))
    let v : Fin _ → ℤ := fun idx =>
      let p := reindex.symm idx
      knBlockCoord (h p.2.1) (σ p.2.1) (X p.1) p.2.2 ω.1
    rest.applyZ ω.2 v

/-- Real-vector squared ℓ₂ norm `∑ i, (v i)²`. -/
def sqNormR {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, (v i) ^ 2

/-- Real-vector ℓ₂ norm `√(∑ i, (v i)²)`. -/
noncomputable def l2NormR {d : ℕ} (v : Fin d → ℝ) : ℝ := Real.sqrt (sqNormR v)

/-- Joint measurability of `(ω, w) ↦ C.applyR ω w` (needed for product-measure Tonelli composition). -/
theorem KNChain.measurable_applyR_joint {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) →
      Measurable (fun p : C.Space × (Fin d_in → ℝ) => C.applyR p.1 p.2)
  | .nil _ => measurable_snd
  | .cons (M := M) (n := n) _ _ Ω mΩ μ _ h σ hKN reindex rest => by
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace rest.Space := rest.mSpace
    have hstage : Measurable (fun p : (Ω × rest.Space) × (Fin (M * n) → ℝ) =>
        fun idx => knBlockCoordR (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
          (fun j => p.2 (finProdFinEquiv ((reindex.symm idx).1, j))) (reindex.symm idx).2.2 p.1.1) := by
      refine measurable_pi_lambda _ fun idx => Finset.measurable_sum Finset.univ fun j _ => ?_
      have hcond : MeasurableSet {p : (Ω × rest.Space) × (Fin (M * n) → ℝ) |
          h (reindex.symm idx).2.1 j p.1.1 = (reindex.symm idx).2.2} :=
        measurableSet_eq_fun (((hKN.block _).hash_unif j).measurable.comp (measurable_fst.comp measurable_fst))
          measurable_const
      have hval : Measurable (fun p : (Ω × rest.Space) × (Fin (M * n) → ℝ) =>
          (σ (reindex.symm idx).2.1 j p.1.1 : ℝ) * p.2 (finProdFinEquiv ((reindex.symm idx).1, j))) :=
        ((Measurable.of_discrete.comp (((hKN.block _).sign_rad j).measurable.comp
          (measurable_fst.comp measurable_fst))).mul
          ((measurable_pi_apply _).comp measurable_snd))
      exact Measurable.ite hcond hval measurable_const
    exact rest.measurable_applyR_joint.comp ((measurable_snd.comp measurable_fst).prodMk hstage)

/-- Joint measurability of `(ω, w) ↦ C.applyZ ω w` (discrete input `Fin d_in → ℤ`). -/
theorem KNChain.measurable_applyZ_joint {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) →
      Measurable (fun p : C.Space × (Fin d_in → ℤ) => C.applyZ p.1 p.2)
  | .nil _ => measurable_snd
  | .cons (M := M) (n := n) _ _ Ω mΩ μ _ h σ hKN reindex rest => by
    letI : MeasurableSpace Ω := mΩ
    letI : MeasurableSpace rest.Space := rest.mSpace
    have hstage : Measurable (fun p : (Ω × rest.Space) × (Fin (M * n) → ℤ) =>
        fun idx => knBlockCoord (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
          (fun j => p.2 (finProdFinEquiv ((reindex.symm idx).1, j))) (reindex.symm idx).2.2 p.1.1) := by
      refine measurable_pi_lambda _ fun idx => Finset.measurable_sum Finset.univ fun j _ => ?_
      have hcond : MeasurableSet {p : (Ω × rest.Space) × (Fin (M * n) → ℤ) |
          h (reindex.symm idx).2.1 j p.1.1 = (reindex.symm idx).2.2} :=
        measurableSet_eq_fun (((hKN.block _).hash_unif j).measurable.comp (measurable_fst.comp measurable_fst))
          measurable_const
      have hval : Measurable (fun p : (Ω × rest.Space) × (Fin (M * n) → ℤ) =>
          σ (reindex.symm idx).2.1 j p.1.1 * p.2 (finProdFinEquiv ((reindex.symm idx).1, j))) :=
        ((((hKN.block _).sign_rad j).measurable.comp (measurable_fst.comp measurable_fst)).mul
          ((measurable_pi_apply _).comp measurable_snd))
      exact Measurable.ite hcond hval measurable_const
    exact rest.measurable_applyZ_joint.comp ((measurable_snd.comp measurable_fst).prodMk hstage)

/-- Congruence of `KNChain.applyZ` modulo `q`: reducing the input vector via `centeredMod q`
does not change `centeredMod q (C.applyZ ω w i)` at the output! -/
theorem KNChain.centeredMod_applyZ_congr {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) →
      ∀ (q : ℕ) (ω : C.Space) (w : Fin d_in → ℤ) (i : Fin d_out),
        centeredMod q (C.applyZ ω (fun j => centeredMod q (w j)) i) =
          centeredMod q (C.applyZ ω w i)
  | .nil _, q, _, w, i => centeredMod_eq_of_mod_eq (centeredMod_mod_eq (w i))
  | .cons _ _ _ _ _ _ h σ _ reindex rest, q, ω, w, i => by
    let v1 : Fin _ → ℤ := fun idx =>
      knBlockCoord (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
        (fun j => centeredMod q (w (finProdFinEquiv ((reindex.symm idx).1, j))))
        (reindex.symm idx).2.2 ω.1
    let v2 : Fin _ → ℤ := fun idx =>
      knBlockCoord (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
        (fun j => w (finProdFinEquiv ((reindex.symm idx).1, j)))
        (reindex.symm idx).2.2 ω.1
    have hstage_eq : (fun idx => centeredMod q (v1 idx)) = fun idx => centeredMod q (v2 idx) := by
      funext idx
      dsimp only [v1, v2, knBlockCoord]
      have h1 : (∑ j : Fin _, if h (reindex.symm idx).2.1 j ω.1 = (reindex.symm idx).2.2
            then σ (reindex.symm idx).2.1 j ω.1 * centeredMod q (w (finProdFinEquiv ((reindex.symm idx).1, j))) else 0) =
          ∑ j : Fin _, (if h (reindex.symm idx).2.1 j ω.1 = (reindex.symm idx).2.2
            then σ (reindex.symm idx).2.1 j ω.1 else 0) *
            centeredMod q (w (finProdFinEquiv ((reindex.symm idx).1, j))) :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have h2 : (∑ j : Fin _, if h (reindex.symm idx).2.1 j ω.1 = (reindex.symm idx).2.2
            then σ (reindex.symm idx).2.1 j ω.1 * w (finProdFinEquiv ((reindex.symm idx).1, j)) else 0) =
          ∑ j : Fin _, (if h (reindex.symm idx).2.1 j ω.1 = (reindex.symm idx).2.2
            then σ (reindex.symm idx).2.1 j ω.1 else 0) *
            w (finProdFinEquiv ((reindex.symm idx).1, j)) :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1, h2]
      exact centeredMod_sum_mul_centeredMod Finset.univ q _ _
    change centeredMod q (rest.applyZ ω.2 v1 i) = centeredMod q (rest.applyZ ω.2 v2 i)
    rw [← rest.centeredMod_applyZ_congr q ω.2 v1 i, hstage_eq, rest.centeredMod_applyZ_congr q ω.2 v2 i]

/-- Auxiliary squared-norm completeness recursion for `KNChain`. -/
private theorem KNChain.completeness_sq {m_max ℓ d_in d_out : ℕ} :
    (C : KNChain m_max ℓ d_in d_out) → ∀ (w : Fin d_in → ℝ),
      C.measure.real {ω | (121 : ℝ) ^ ℓ * sqNormR w < sqNormR (C.applyR ω w)} ≤
        (ℓ : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ))
  | .nil _, w => by
    have hemp : {ω : Unit | (121 : ℝ) ^ 0 * sqNormR w < sqNormR w} = ∅ := by ext ω; simp
    change (Measure.dirac ()).real {ω : Unit | (121 : ℝ) ^ 0 * sqNormR w < sqNormR w} ≤ _
    rw [hemp, measureReal_empty]; simp
  | .cons (ℓ := ℓ') (M := M) (n := n) (d_next := d_next) _ _ Ω mΩ μ hμ h σ hKN reindex rest, w => by
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    letI : MeasurableSpace rest.Space := rest.mSpace
    letI : IsProbabilityMeasure rest.measure := rest.instIsProbabilityMeasure
    let X : Fin M → Fin n → ℝ := fun k j => w (finProdFinEquiv (k, j))
    have hX_norm : matSqNorm X = sqNormR w := by
      unfold matSqNorm sqNormR
      rw [← Finset.sum_product']
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
    let v1 : Ω → (Fin d_next → ℝ) := fun ω₁ idx =>
      knBlockCoordR (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
        (X (reindex.symm idx).1) (reindex.symm idx).2.2 ω₁
    have hv1_norm : ∀ ω₁, sqNormR (v1 ω₁) = knStageEnergy h σ X ω₁ := by
      intro ω₁
      unfold sqNormR knStageEnergy knBlockEnergy
      rw [Fintype.sum_equiv reindex.symm _
        (fun p => (knBlockCoordR (h p.2.1) (σ p.2.1) (X p.1) p.2.2 ω₁) ^ 2) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
    have hE1_meas : Measurable (fun ω₁ => sqNormR (v1 ω₁)) := by
      have hrew : (fun ω₁ => sqNormR (v1 ω₁)) = knStageEnergy h σ X := funext hv1_norm
      rw [hrew]
      exact Finset.measurable_sum Finset.univ fun k _ =>
        Finset.measurable_sum Finset.univ fun b _ => measurable_knBlockEnergy (hKN.block b) (X k)
    have hE2_meas : Measurable (fun p : Ω × rest.Space => sqNormR (rest.applyR p.2 (v1 p.1))) := by
      have hv1_meas : Measurable v1 := by
        refine measurable_pi_lambda _ fun idx => Finset.measurable_sum Finset.univ fun j _ => ?_
        exact Measurable.ite
          (measurableSet_eq_fun ((hKN.block _).hash_unif j).measurable measurable_const)
          ((Measurable.of_discrete.comp ((hKN.block _).sign_rad j).measurable).mul_const _)
          measurable_const
      have happ : Measurable (fun p : Ω × rest.Space => rest.applyR p.2 (v1 p.1)) :=
        rest.measurable_applyR_joint.comp (measurable_snd.prodMk (hv1_meas.comp measurable_fst))
      exact Finset.measurable_sum Finset.univ fun i _ => ((measurable_pi_apply i).comp happ).pow_const 2
    have h1 : μ.real {ω₁ | (121 : ℝ) * sqNormR w < sqNormR (v1 ω₁)} ≤ (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by
      have hset : {ω₁ | (121 : ℝ) * sqNormR w < sqNormR (v1 ω₁)} =
          {ω₁ | 121 * matSqNorm X < knStageEnergy h σ X ω₁} := by
        ext ω₁; simp [hX_norm, hv1_norm]
      rw [hset]
      exact knStage_upper_tail_11 hKN X
    have h2 : ∀ ω₁, sqNormR (v1 ω₁) ≤ (121 : ℝ) * sqNormR w →
        rest.measure.real {ω₂ | (121 : ℝ) ^ ℓ' * sqNormR (v1 ω₁) < sqNormR (rest.applyR ω₂ (v1 ω₁))} ≤
          (ℓ' : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) :=
      fun ω₁ _ => rest.completeness_sq (v1 ω₁)
    have hcomp := prod_upper_tail_lt_le (μ₁ := μ) (μ₂ := rest.measure)
      (E₁ := fun ω₁ => sqNormR (v1 ω₁))
      (E₂ := fun p => sqNormR (rest.applyR p.2 (v1 p.1)))
      (E₀ := sqNormR w) (β₁ := 121) (β₂ := (121 : ℝ) ^ ℓ')
      (δ₁ := (2 : ℝ) ^ (-(1298 / 10 : ℝ))) (δ₂ := (ℓ' : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)))
      (by positivity) (by positivity) hE1_meas hE2_meas h1 h2
    have hpow_eq : (121 : ℝ) * (121 : ℝ) ^ ℓ' = (121 : ℝ) ^ (ℓ' + 1) := by ring
    have hadd_eq : (2 : ℝ) ^ (-(1298 / 10 : ℝ)) + (ℓ' : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) =
        ((ℓ' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by push_cast; ring
    rw [hpow_eq, hadd_eq] at hcomp
    exact hcomp

/-- **Theorem 3.14 Part 1 (Completeness for general `ℓ`-level composed KN chains, 0 axioms):**
For every `ℓ`-level composed chain `C` and every `w : Fin d_in → ℝ`:
`Pr[11^ℓ · ‖w‖₂ < ‖Π^{(ℓ)} w‖₂] ≤ ℓ · 2^{-129.8}`. -/
theorem KNChain.completeness {m_max ℓ d_in d_out : ℕ}
    (C : KNChain m_max ℓ d_in d_out) (w : Fin d_in → ℝ) :
    C.measure.real {ω | (11 : ℝ) ^ ℓ * l2NormR w < l2NormR (C.applyR ω w)} ≤
      (ℓ : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by
  have hsub : {ω | (11 : ℝ) ^ ℓ * l2NormR w < l2NormR (C.applyR ω w)} ⊆
      {ω | (121 : ℝ) ^ ℓ * sqNormR w < sqNormR (C.applyR ω w)} := by
    intro ω hω
    have hnn : 0 ≤ (11 : ℝ) ^ ℓ * l2NormR w := by unfold l2NormR; positivity
    have hsq_lt := mul_self_lt_mul_self hnn hω
    have hsq_w : 0 ≤ sqNormR w := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq_out : 0 ≤ sqNormR (C.applyR ω w) := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [← sq, ← sq, mul_pow, ← pow_mul, mul_comm ℓ 2, pow_mul] at hsq_lt
    unfold l2NormR at hsq_lt
    rw [Real.sq_sqrt hsq_w, Real.sq_sqrt hsq_out] at hsq_lt
    have h121 : (11 : ℝ) ^ 2 = 121 := by norm_num
    rwa [h121] at hsq_lt
  exact (measureReal_mono hsub).trans (C.completeness_sq w)

/-- Auxiliary modular soundness recursion for `KNChain` (cleanly tracks `ℓ = 0` strictness). -/
private theorem KNChain.modq_soundness_aux {m_max ℓ d_in d_out : ℕ}
    (hm_max : m_max ≤ 2 ^ 15) :
    (C : KNChain m_max ℓ d_in d_out) →
      ∀ {q : ℕ} (_hq : 0 < q) (w : Fin d_in → ℤ) {θ : ℝ} (_hθ : 0 < θ)
        (_hθq : θ ≤ (q : ℝ) / (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ ℓ))
        (_hw_bal : ∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2)
        (_hw_long : (ℓ = 0 → θ < l2Norm w) ∧ (0 < ℓ → θ ≤ l2Norm w)),
      C.measure.real {ω | l2Norm (fun i => centeredMod q (C.applyZ ω w i)) ≤ (Real.sqrt 5) ^ ℓ * θ} ≤
        (ℓ : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ))
  | .nil _, q, hq, w, θ, _, _, hw_bal, hw_long => by
    have hlt : θ < l2Norm w := hw_long.1 rfl
    have heq : l2Norm (fun i => centeredMod q (w i)) = l2Norm w := by
      unfold l2Norm sqNorm
      congr 1; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sq_abs ((centeredMod q (w i) : ℤ) : ℝ), abs_centeredMod_eq_of_abs_le_half_q hq (hw_bal i),
        sq_abs]
    have hemp : {ω : Unit | l2Norm (fun i => centeredMod q (w i)) ≤ (Real.sqrt 5) ^ 0 * θ} = ∅ := by
      ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le, pow_zero, one_mul]
      rw [heq]; exact hlt
    change (Measure.dirac ()).real {ω : Unit | l2Norm (fun i => centeredMod q (w i)) ≤ (Real.sqrt 5) ^ 0 * θ} ≤ _
    rw [hemp, measureReal_empty]; simp
  | .cons (ℓ := ℓ') (M := M) (n := n) (d_next := d_next) (d_out := d_out)
      hM_pos hM_le Ω mΩ μ hμ h σ hKN reindex rest, q, hq, w, θ, hθ, hθq, hw_bal, hw_long => by
    letI : MeasurableSpace Ω := mΩ
    letI : IsProbabilityMeasure μ := hμ
    letI : MeasurableSpace rest.Space := rest.mSpace
    letI : IsProbabilityMeasure rest.measure := rest.instIsProbabilityMeasure
    have hM_le15 : M ≤ 2 ^ 15 := hM_le.trans hm_max
    have hm_max_pos : 0 < m_max := lt_of_lt_of_le hM_pos hM_le
    have hw_le : θ ≤ l2Norm w := hw_long.2 (Nat.succ_pos ℓ')
    let X : Fin M → Fin n → ℤ := fun k j => w (finProdFinEquiv (k, j))
    have hX_bal : ∀ k j, |(X k j : ℝ)| ≤ (q : ℝ) / 2 := fun k j => hw_bal (finProdFinEquiv (k, j))
    have hX_norm : matSqNorm (fun k j => (X k j : ℝ)) = sqNorm w := by
      unfold matSqNorm sqNorm
      rw [← Finset.sum_product']
      exact Fintype.sum_equiv finProdFinEquiv _ _ fun _ => rfl
    have hX_long : θ ^ 2 ≤ matSqNorm (fun k j => (X k j : ℝ)) := by
      rw [hX_norm, ← l2Norm_sq]
      nlinarith [hw_le, hθ, l2Norm_nonneg w]
    let v1_raw : Ω → (Fin d_next → ℤ) := fun ω₁ idx =>
      knBlockCoord (h (reindex.symm idx).2.1) (σ (reindex.symm idx).2.1)
        (X (reindex.symm idx).1) (reindex.symm idx).2.2 ω₁
    let v1_mod : Ω → (Fin d_next → ℤ) := fun ω₁ idx => centeredMod q (v1_raw ω₁ idx)
    have hv1_norm : ∀ ω₁, l2Norm (v1_mod ω₁) = knStageModL2Norm h σ X q ω₁ := by
      intro ω₁
      unfold l2Norm sqNorm knStageModL2Norm knStageModSqNorm
      congr 1
      rw [Fintype.sum_equiv reindex.symm _
        (fun p => ((centeredMod q (knBlockCoord (h p.2.1) (σ p.2.1) (X p.1) p.2.2 ω₁) : ℤ) : ℝ) ^ 2)
        (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => Fintype.sum_prod_type _
    have hv1_raw_meas : Measurable v1_raw := by
      refine measurable_pi_lambda _ fun idx => Finset.measurable_sum Finset.univ fun j _ => ?_
      exact (Measurable.of_discrete (f := fun p : Fin 32 × ℤ =>
          if p.1 = (reindex.symm idx).2.2 then p.2 * X (reindex.symm idx).1 j else 0)).comp
        (((hKN.block _).hash_unif j).measurable.prodMk ((hKN.block _).sign_rad j).measurable)
    have hv1_mod_meas : Measurable v1_mod :=
      (Measurable.of_discrete (f := fun v : Fin d_next → ℤ => fun idx => centeredMod q (v idx))).comp hv1_raw_meas
    have hE1_meas : Measurable (fun ω₁ => l2Norm (v1_mod ω₁)) :=
      (Measurable.of_discrete (f := l2Norm)).comp hv1_mod_meas
    have hE2_meas : Measurable (fun p : Ω × rest.Space =>
        l2Norm (fun i => centeredMod q (rest.applyZ p.2 (v1_raw p.1) i))) := by
      have happ : Measurable (fun p : Ω × rest.Space => rest.applyZ p.2 (v1_raw p.1)) :=
        rest.measurable_applyZ_joint.comp (measurable_snd.prodMk (hv1_raw_meas.comp measurable_fst))
      exact (Measurable.of_discrete (f := fun v : Fin d_out → ℤ =>
        l2Norm (fun i => centeredMod q (v i)))).comp happ
    have hθ1_head : Real.sqrt 5 * θ ≤ (q : ℝ) / (12000 * Real.sqrt (M : ℝ)) := by
      have hsqrt5_ge1 : (1 : ℝ) ≤ Real.sqrt 5 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hpow_ge1 : (1 : ℝ) ≤ (Real.sqrt 5) ^ ℓ' := one_le_pow₀ hsqrt5_ge1
      have hM_sqrt : Real.sqrt (M : ℝ) ≤ Real.sqrt (m_max : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hM_le)
      have hdenom_le : 12000 * Real.sqrt (M : ℝ) * Real.sqrt 5 ≤
          12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ (ℓ' + 1) := by
        rw [pow_succ']
        have h1 : 12000 * Real.sqrt (M : ℝ) ≤ 12000 * Real.sqrt (m_max : ℝ) := by linarith
        have h2 : 12000 * Real.sqrt (M : ℝ) ≤ 12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ ℓ' :=
          h1.trans (le_mul_of_one_le_right (by positivity) hpow_ge1)
        nlinarith [h2, Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
      have hmul : θ * (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ (ℓ' + 1)) ≤ (q : ℝ) := by
        rwa [le_div_iff₀ (by positivity)] at hθq
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hdenom_le, hmul, hθ]
    have h1 : μ.real {ω₁ | l2Norm (v1_mod ω₁) ≤ Real.sqrt 5 * θ} ≤ (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
      have hset : {ω₁ | l2Norm (v1_mod ω₁) ≤ Real.sqrt 5 * θ} =
          {ω₁ | knStageModL2Norm h σ X q ω₁ ≤ Real.sqrt 5 * θ} := by
        ext ω₁; simp [hv1_norm]
      rw [hset]
      exact knStage_modq_soundness hM_pos hM_le15 hq hKN X hθ hθ1_head hX_bal hX_long
    have hθ_next_head : Real.sqrt 5 * θ ≤ (q : ℝ) / (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ ℓ') := by
      rw [le_div_iff₀ (by positivity)]
      have hmul : θ * (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ (ℓ' + 1)) ≤ (q : ℝ) := by
        rwa [le_div_iff₀ (by positivity)] at hθq
      have heq : Real.sqrt 5 * θ * (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ ℓ') =
          θ * (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ (ℓ' + 1)) := by
        rw [pow_succ']; ring
      linarith
    have h2 : ∀ ω₁, Real.sqrt 5 * θ < l2Norm (v1_mod ω₁) →
        rest.measure.real {ω₂ | l2Norm (fun i => centeredMod q (rest.applyZ ω₂ (v1_raw ω₁) i)) ≤
          (Real.sqrt 5) ^ (ℓ' + 1) * θ} ≤ (ℓ' : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by
      intro ω₁ hgt
      have hcongr_set : {ω₂ | l2Norm (fun i => centeredMod q (rest.applyZ ω₂ (v1_raw ω₁) i)) ≤
            (Real.sqrt 5) ^ (ℓ' + 1) * θ} =
          {ω₂ | l2Norm (fun i => centeredMod q (rest.applyZ ω₂ (v1_mod ω₁) i)) ≤
            (Real.sqrt 5) ^ ℓ' * (Real.sqrt 5 * θ)} := by
        ext ω₂
        have hvec : (fun i => centeredMod q (rest.applyZ ω₂ (v1_mod ω₁) i)) =
            fun i => centeredMod q (rest.applyZ ω₂ (v1_raw ω₁) i) :=
          funext fun i => rest.centeredMod_applyZ_congr q ω₂ (v1_raw ω₁) i
        have hpow : (Real.sqrt 5) ^ (ℓ' + 1) * θ = (Real.sqrt 5) ^ ℓ' * (Real.sqrt 5 * θ) := by
          rw [pow_succ]; ring
        simp only [Set.mem_setOf_eq]
        rw [hvec, hpow]
      rw [hcongr_set]
      exact rest.modq_soundness_aux hm_max hq (v1_mod ω₁) (by positivity) hθ_next_head
        (fun idx => abs_centeredMod_le_half_q hq (v1_raw ω₁ idx))
        ⟨fun _ => hgt, fun _ => hgt.le⟩
    have hcomp := prod_fixed_lower_tail_le (μ₁ := μ) (μ₂ := rest.measure)
      (E₁ := fun ω₁ => l2Norm (v1_mod ω₁))
      (E₂ := fun p => l2Norm (fun i => centeredMod q (rest.applyZ p.2 (v1_raw p.1) i)))
      (t₁ := Real.sqrt 5 * θ) (t₂ := (Real.sqrt 5) ^ (ℓ' + 1) * θ)
      (ε₁ := (2 : ℝ) ^ (-(1308 / 10 : ℝ))) (ε₂ := (ℓ' : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)))
      (by positivity) hE1_meas hE2_meas h1 h2
    have hadd_eq : (2 : ℝ) ^ (-(1308 / 10 : ℝ)) + (ℓ' : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) =
        ((ℓ' + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) := by push_cast; ring
    rw [hadd_eq] at hcomp
    exact hcomp

/-- **Theorem 3.14 Part 2 (Modular soundness for general `ℓ`-level composed KN chains, 0 axioms):**
For every `ℓ ≥ 1`-level composed chain `C` with block counts `≤ m_max ≤ 2^15`, every modulus `q > 0`
(odd or even!), every `0 < θ ≤ q / (12000 · √m_max · 5^{ℓ/2})`, and every balanced `w ∈ [-q/2, q/2]^{d_in}`
with `θ ≤ ‖w‖₂`:
`Pr[‖Π^{(ℓ)} w mod q‖₂ ≤ 5^{ℓ/2} · θ] ≤ ℓ · 2^{-130.8}`. -/
theorem KNChain.modq_soundness {m_max ℓ d_in d_out : ℕ} (hℓ : 0 < ℓ)
    (hm_max : m_max ≤ 2 ^ 15) (C : KNChain m_max ℓ d_in d_out)
    {q : ℕ} (hq : 0 < q) (w : Fin d_in → ℤ) {θ : ℝ} (hθ : 0 < θ)
    (hθq : θ ≤ (q : ℝ) / (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ ℓ))
    (hw_bal : ∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2)
    (hw_long : θ ≤ l2Norm w) :
    C.measure.real {ω | l2Norm (fun i => centeredMod q (C.applyZ ω w i)) ≤ (Real.sqrt 5) ^ ℓ * θ} ≤
      (ℓ : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) :=
  C.modq_soundness_aux hm_max hq w hθ hθq hw_bal ⟨fun h0 => absurd h0 hℓ.ne', fun _ => hw_long⟩

/-- **Theorem 3.14 Concrete `ℓ = 2` Corollary (128-bit single-shot completeness & modular soundness):**
For any 2-level composed Kane–Nelson chain `C : KNChain m_max 2 d_in d_out` (`m_max ≤ 2^15`),
both completeness (at factor `121`) and modular soundness (at threshold `5 · θ`, extraction slack `24.2`)
hold with failure probability strictly below `2^{-128}`! -/
theorem KNChain.two_level_128 {m_max d_in d_out : ℕ}
    (hm_max : m_max ≤ 2 ^ 15) (C : KNChain m_max 2 d_in d_out) :
    (∀ w : Fin d_in → ℝ,
      C.measure.real {ω | 121 * l2NormR w < l2NormR (C.applyR ω w)} < (2 : ℝ) ^ (-(128 : ℤ))) ∧
    (∀ (q : ℕ), 0 < q → ∀ (w : Fin d_in → ℤ) (θ : ℝ), 0 < θ →
      θ ≤ (q : ℝ) / (60000 * Real.sqrt (m_max : ℝ)) →
      (∀ j, |(w j : ℝ)| ≤ (q : ℝ) / 2) → θ ≤ l2Norm w →
      C.measure.real {ω | l2Norm (fun i => centeredMod q (C.applyZ ω w i)) ≤ 5 * θ} <
        (2 : ℝ) ^ (-(128 : ℤ))) := by
  have h2_1298 : (2 : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) < (2 : ℝ) ^ (-(128 : ℤ)) := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(1298 / 10 : ℝ)) = (2 : ℝ) ^ (-(1288 / 10 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    rw [h1, ← Real.rpow_intCast (2 : ℝ) (-(128 : ℤ))]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h2_1308 : (2 : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) < (2 : ℝ) ^ (-(128 : ℤ)) := by
    have h1 : (2 : ℝ) * (2 : ℝ) ^ (-(1308 / 10 : ℝ)) = (2 : ℝ) ^ (-(1298 / 10 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; norm_num
    rw [h1, ← Real.rpow_intCast (2 : ℝ) (-(128 : ℤ))]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  constructor
  · intro w
    have hc := C.completeness w
    have h121 : (11 : ℝ) ^ 2 = 121 := by norm_num
    rw [h121] at hc
    exact lt_of_le_of_lt hc (by simpa using h2_1298)
  · intro q hq w θ hθ hθq hw_bal hw_long
    have hsq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hθq' : θ ≤ (q : ℝ) / (12000 * Real.sqrt (m_max : ℝ) * (Real.sqrt 5) ^ 2) := by
      rw [hsq5]; convert hθq using 2; ring
    have hs := C.modq_soundness (by norm_num) hm_max hq w hθ hθq' hw_bal hw_long
    rw [hsq5] at hs
    exact lt_of_le_of_lt hs (by simpa using h2_1308)

end Talon.ComposedKNModular
