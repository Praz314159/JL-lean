/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.MeanValue
import Talon.Defs
import Talon.Case3
import Talon.Analytic.FejerSmallBall

/-!
# Kane–Nelson block-sparse Johnson–Lindenstrauss projection — mod-`q` soundness (0 axioms)

A Kane–Nelson block-sparse JL matrix `J ∈ {-1, 0, +1}^{(s·B) × m}` consists of `s` independent
blocks, each of `B` rows. In each block `b`, every column `j` independently picks one uniform row
`h b j ∈ Fin B` and one uniform Rademacher sign `σ b j ∈ {-1, +1}`, contributing `σ b j · w j` to
row `h b j` and `0` to all other rows in block `b`.

Unlike the dense ternary BS23/RoKoko route (which assumes `BerryEsseenHyp` + `GaussianSmallBallHyp`
for Case 3), **all three cases of Kane–Nelson mod-`q` soundness are elementary and CLT-free**:

1. **Case 2 (peaked witness, `|centeredMod q (w j⋆)| > 2c`):** deterministic 5-line pigeonhole
   lemma (`knBlock_at_most_one_row`) shows at most one row `r ∈ Fin B` can keep all `B` rows
   within `≤ c` mod `q`; independence of `h j⋆` gives per-block probability `≤ 1 / B`
   (`knBlock_case2_perBlock`), and `s` independent blocks give `≤ (1 / B) ^ s`
   (`knMatrix_case2_bound`).
2. **Case 3 (spread long witness, `‖w‖₂ ≥ T₁`, `‖w‖∞ ≤ q / (4L)`):** the **row-sum** of each block
   `∑_{r : Fin B} (J⁽ᵇ⁾ w)ᵣ = ∑_{j : Fin m} σ_{b,j} wⱼ` is an exact dense Rademacher inner product
   independent of the hash `h` (`knBlock_rowSum_eq`); Cauchy–Schwarz lifts `‖Z⁽ᵇ⁾ mod q‖₂ ≤ c` to
   `|rowSum mod q| ≤ √B · c` (`abs_centeredMod_sum_le_sqrt_mul_l2Norm`); `Talon.Analytic.FejerSmallBall`
   then gives the explicit per-block bound `≤ (1 + (2/L) ∑ (L-u) exp(-2π²u²‖w‖₂²/q²)) / (L cos²(…))`
   with **zero Berry–Esseen and zero Gaussian small-ball axioms** (`knBlock_case3_perBlock`).
3. **Case 1 (short witness, no wrap + 4-moment lower tail):**
   * `projModL2Norm_eq_l2Norm_of_lt_half_q`: `‖z‖₂ < q/2` implies `centeredMod q` is the identity.
   * `simplex_S4_sq_sub_S8_le_quarter`: `S₄² - S₈ ≤ (1 - S₄)/4` on the simplex (controls the
     dominant `O(1/B)` term of the 4th central moment `E[(Y_b - 1)⁴]`).
   * `quartic_majorant_ge_exp_neg`: Rolle's theorem shows any quartic `Q(y)` with `c₄ > 0`
     interpolating `e^{-λy}` at `0` (value) and `0 < a < b` (value + derivative) dominates
     `e^{-λy}` on all of `[0, ∞)`, yielding the 4-moment Chernoff lower tail at `(n=1024, s=32, B=32)`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.KaneNelson

/-! ### 1. Rademacher signs, uniform block hashes, and Kane–Nelson blocks -/

/-- A Rademacher sign random variable `σ : Ω → ℤ`: measurable, valued in `{-1, 1}` a.s., mean `0`. -/
structure IsRademacherInt {Ω : Type*} [MeasurableSpace Ω] (σ : Ω → ℤ) (μ : Measure Ω) : Prop where
  measurable : Measurable σ
  mem : ∀ᵐ ω ∂μ, σ ω = -1 ∨ σ ω = 1
  mean_zero : ∫ ω, (σ ω : ℝ) ∂μ = 0

/-- `E[cos(t · σ)] = cos t` for a Rademacher sign `σ ∈ {-1, 1}`. -/
theorem IsRademacherInt.integral_cos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {σ : Ω → ℤ} (h : IsRademacherInt σ μ) (t : ℝ) :
    ∫ ω, Real.cos (t * (σ ω : ℝ)) ∂μ = Real.cos t := by
  have hae : ∀ᵐ ω ∂μ, Real.cos (t * (σ ω : ℝ)) = Real.cos t := by
    filter_upwards [h.mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1]
    · push_cast; rw [mul_neg_one, Real.cos_neg]
    · push_cast; rw [mul_one]
  rw [integral_congr_ae hae, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul]

/-- `E[sin(t · σ)] = 0` for a Rademacher sign `σ ∈ {-1, 1}`. -/
theorem IsRademacherInt.integral_sin {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → ℤ} (h : IsRademacherInt σ μ) (t : ℝ) :
    ∫ ω, Real.sin (t * (σ ω : ℝ)) ∂μ = 0 := by
  have hae : ∀ᵐ ω ∂μ, Real.sin (t * (σ ω : ℝ)) = (σ ω : ℝ) * Real.sin t := by
    filter_upwards [h.mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1]
    · push_cast; rw [mul_neg_one, Real.sin_neg]; ring
    · push_cast; rw [mul_one]; ring
  rw [integral_congr_ae hae, integral_mul_const, h.mean_zero, zero_mul]

/-- A uniform hash coordinate `h : Ω → Fin B`: measurable and every bucket has probability `1 / B`. -/
structure IsUniformFin {Ω : Type*} [MeasurableSpace Ω] {B : ℕ} (h : Ω → Fin B) (μ : Measure Ω) :
    Prop where
  measurable : Measurable h
  prob_eq : ∀ r : Fin B, μ.real {ω | h ω = r} = 1 / (B : ℝ)

/-- Output coordinate `r ∈ Fin B` of a single Kane–Nelson block `(h, σ)` applied to `w : Fin m → ℤ`:
each column `j` lands in its unique bucket `h j ω` with sign `σ j ω`. -/
def knBlockCoord {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (r : Fin B) (ω : Ω) : ℤ :=
  ∑ j : Fin m, if h j ω = r then σ j ω * w j else 0

/-- The reduced ℓ₂ norm `‖J⁽ᵇ⁾ w mod q‖₂` of a single Kane–Nelson block. -/
noncomputable def knBlockModL2Norm {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℤ) (q : ℕ) (ω : Ω) : ℝ :=
  l2Norm (fun r => centeredMod q (knBlockCoord h σ w r ω))

/-- The integer vector of a single Kane–Nelson block `r ↦ (J⁽ᵇ⁾ w)ᵣ`. -/
def knBlockVec {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (ω : Ω) : Fin B → ℤ :=
  fun r => knBlockCoord h σ w r ω

/-! ### 2. Modular residue helpers (`centeredMod`) -/

/-- `|centeredMod q z| ≤ |z|` for every `z : ℤ` and `0 < q`: the balanced residue is the shortest
representative modulo `q`. -/
theorem abs_centeredMod_le_abs {q : ℕ} (hq : 0 < q) (z : ℤ) :
    |(centeredMod q z : ℝ)| ≤ |(z : ℝ)| := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- Either `Int.bdiv z q = 0` (so `centeredMod q z = z`), or `|z| ≥ q/2 ≥ |centeredMod q z|`.
  have hz : z = centeredMod q z + (q : ℤ) * Int.bdiv z q := by
    simp only [centeredMod]; rw [Int.bmod_eq_self_sub_mul_bdiv]; ring
  rcases eq_or_ne (Int.bdiv z q) 0 with hk0 | hk0
  · have hEq : z = centeredMod q z := by rw [hk0, mul_zero, add_zero] at hz; exact hz
    rw [← hEq]
  · -- When `bdiv z q ≠ 0`, `|z| ≥ q - |centeredMod q z|` and `|centeredMod q z| ≤ q / 2`.
    have hbmod_le : |(centeredMod q z : ℝ)| ≤ (q : ℝ) / 2 := by
      simp only [centeredMod]
      have hlo : -((q : ℤ) / 2 : ℤ) ≤ Int.bmod z q := Int.le_bmod hq
      have hhi : Int.bmod z q ≤ ((q : ℤ) - 1) / 2 := Int.bmod_le hq
      have hloR : -((q : ℝ) / 2) ≤ (Int.bmod z q : ℝ) := by
        have h1 : (((q : ℤ) / 2 : ℤ) : ℝ) ≤ (q : ℝ) / 2 := by
          have : 2 * ((q : ℤ) / 2) ≤ (q : ℤ) := by omega
          have hR : (2 : ℝ) * (((q : ℤ) / 2 : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        have h2 : -(((q : ℤ) / 2 : ℤ) : ℝ) ≤ (Int.bmod z q : ℝ) := by exact_mod_cast hlo
        linarith
      have hhiR : (Int.bmod z q : ℝ) ≤ (q : ℝ) / 2 := by
        have h1 : ((((q : ℤ) - 1) / 2 : ℤ) : ℝ) ≤ (q : ℝ) / 2 := by
          have : 2 * (((q : ℤ) - 1) / 2) ≤ (q : ℤ) := by omega
          have hR : (2 : ℝ) * ((((q : ℤ) - 1) / 2 : ℤ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
          linarith
        have h2 : (Int.bmod z q : ℝ) ≤ ((((q : ℤ) - 1) / 2 : ℤ) : ℝ) := by exact_mod_cast hhi
        exact h2.trans h1
      exact abs_le.mpr ⟨hloR, hhiR⟩
    have hdecomp : (z : ℝ) = (centeredMod q z : ℝ) + (q : ℝ) * (Int.bdiv z q : ℝ) := by
      exact_mod_cast hz
    have hk1 : (1 : ℝ) ≤ |(Int.bdiv z q : ℝ)| := by
      have h1 : (1 : ℤ) ≤ |Int.bdiv z q| := Int.one_le_abs hk0
      calc (1 : ℝ) ≤ ((|Int.bdiv z q| : ℤ) : ℝ) := by exact_mod_cast h1
        _ = |(Int.bdiv z q : ℝ)| := by rw [Int.cast_abs]
    have hrev : |(q : ℝ) * (Int.bdiv z q : ℝ)| - |(centeredMod q z : ℝ)| ≤ |(z : ℝ)| := by
      have ht := abs_sub_abs_le_abs_sub ((q : ℝ) * (Int.bdiv z q : ℝ)) (-(centeredMod q z : ℝ))
      rw [abs_neg] at ht
      have e : (q : ℝ) * (Int.bdiv z q : ℝ) - -(centeredMod q z : ℝ) = (z : ℝ) := by
        rw [hdecomp]; ring
      rwa [e] at ht
    have habs : |(q : ℝ) * (Int.bdiv z q : ℝ)| = (q : ℝ) * |(Int.bdiv z q : ℝ)| := by
      rw [abs_mul, abs_of_nonneg hqpos.le]
    nlinarith [hk1, hqpos, hrev, habs, hbmod_le, mul_le_mul_of_nonneg_left hk1 hqpos.le]

/-- Congruent integers modulo `q` have the same `centeredMod q`. -/
theorem centeredMod_eq_of_mod_eq {q : ℕ} {a b : ℤ} (h : a % (q : ℤ) = b % (q : ℤ)) :
    centeredMod q a = centeredMod q b := by
  simp only [centeredMod, Int.bmod_def, h]

/-- Subadditivity of `|centeredMod q ·|`: `|centeredMod q (x - y)| ≤ |centeredMod q x| + |centeredMod q y|`. -/
theorem abs_centeredMod_sub_le {q : ℕ} (hq : 0 < q) (x y : ℤ) :
    |(centeredMod q (x - y) : ℝ)| ≤ |(centeredMod q x : ℝ)| + |(centeredMod q y : ℝ)| := by
  have hmod : (x - y) % (q : ℤ) = (centeredMod q x - centeredMod q y) % (q : ℤ) := by
    simp only [centeredMod]
    rw [Int.sub_emod, Int.sub_emod (Int.bmod x q), Int.bmod_emod, Int.bmod_emod]
  rw [centeredMod_eq_of_mod_eq hmod]
  calc |(centeredMod q (centeredMod q x - centeredMod q y) : ℝ)|
      ≤ |((centeredMod q x - centeredMod q y : ℤ) : ℝ)| := abs_centeredMod_le_abs hq _
    _ = |(centeredMod q x : ℝ) - (centeredMod q y : ℝ)| := by push_cast; rfl
    _ ≤ |(centeredMod q x : ℝ)| + |(centeredMod q y : ℝ)| := abs_sub _ _

/-- Triangle inequality for finite sums under `centeredMod q`. -/
theorem abs_centeredMod_sum_le {ι : Type*} {q : ℕ} (hq : 0 < q) (s : Finset ι) (f : ι → ℤ) :
    |(centeredMod q (∑ i ∈ s, f i) : ℝ)| ≤ ∑ i ∈ s, |(centeredMod q (f i) : ℝ)| := by
  classical
  have hmod : (∑ i ∈ s, f i) % (q : ℤ) = (∑ i ∈ s, centeredMod q (f i)) % (q : ℤ) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Int.add_emod, Int.add_emod (centeredMod q (f a)),
        ih]
      simp only [centeredMod, Int.bmod_emod]
  rw [centeredMod_eq_of_mod_eq hmod]
  calc |(centeredMod q (∑ i ∈ s, centeredMod q (f i)) : ℝ)|
      ≤ |((∑ i ∈ s, centeredMod q (f i) : ℤ) : ℝ)| := abs_centeredMod_le_abs hq _
    _ = |∑ i ∈ s, (centeredMod q (f i) : ℝ)| := by push_cast; rfl
    _ ≤ ∑ i ∈ s, |(centeredMod q (f i) : ℝ)| := abs_sum_le_sum_abs _ _

/-- `|centeredMod q (-z)| = |centeredMod q z|` when `|(z : ℝ)| < q / 2`. Even simpler:
if `|centeredMod q z| > 2c` and `|z| < q / 2`, then for `s ∈ {-1, 1}`, `|centeredMod q (s * z)| = |z|`. -/
theorem centeredMod_eq_self_of_abs_lt {q : ℕ} (_hq : 0 < q) {z : ℤ}
    (hz : |(z : ℝ)| < (q : ℝ) / 2) : centeredMod q z = z := by
  have hlo : -((q : ℤ) / 2 : ℤ) ≤ z := by
    have h1 : -((q : ℝ) / 2) < (z : ℝ) := (abs_lt.mp hz).1
    have h2 : (q : ℝ) / 2 - 1 / 2 ≤ (((q : ℤ) / 2 : ℤ) : ℝ) := by
      have : (q : ℤ) - 1 ≤ 2 * ((q : ℤ) / 2) := by omega
      have hR : (q : ℝ) - 1 ≤ 2 * (((q : ℤ) / 2 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : -(((q : ℤ) / 2 : ℤ) : ℝ) - 1 < (z : ℝ) := by linarith
    have h4 : -((q : ℤ) / 2) - 1 < z := by exact_mod_cast h3
    omega
  have hhi : z < (((q + 1 : ℕ) / 2 : ℕ) : ℤ) := by
    have h1 : (z : ℝ) < (q : ℝ) / 2 := (abs_lt.mp hz).2
    have h2 : (q : ℝ) / 2 ≤ ((((q + 1 : ℕ) / 2 : ℕ) : ℤ) : ℝ) := by
      have : (q : ℤ) ≤ 2 * (((q + 1 : ℕ) / 2 : ℕ) : ℤ) := by omega
      have hR : (q : ℝ) ≤ 2 * ((((q + 1 : ℕ) / 2 : ℕ) : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    have h3 : (z : ℝ) < ((((q + 1 : ℕ) / 2 : ℕ) : ℤ) : ℝ) := h1.trans_le h2
    exact_mod_cast h3
  simp only [centeredMod, Int.bmod_def]
  rcases le_or_gt 0 z with hz0 | hz0
  · have hmod : z % (q : ℤ) = z := Int.emod_eq_of_lt hz0 (by omega)
    rw [hmod, if_pos (by omega)]
  · have hmod : z % (q : ℤ) = z + (q : ℤ) := by
      rw [← Int.add_emod_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod, if_neg (by omega)]
    ring

/-- Exact modular magnitude identity up to the even-`q` endpoint: if `0 < q` and `|(z : ℝ)| ≤ q / 2`,
then `|(centeredMod q z : ℝ)| = |(z : ℝ)|`. -/
theorem abs_centeredMod_eq_of_abs_le {q : ℕ} (hq : 0 < q) {z : ℤ}
    (hz : |(z : ℝ)| ≤ (q : ℝ) / 2) :
    |(centeredMod q z : ℝ)| = |(z : ℝ)| := by
  rcases lt_or_eq_of_le hz with hlt | heq
  · rw [centeredMod_eq_self_of_abs_lt hq hlt]
  · have h2 : 2 * |(z : ℝ)| = (q : ℝ) := by linarith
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
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-! ### 3. Case 2 (peaked mod-`q` witness): 5-line pigeonhole → `B⁻ˢ` -/

/-- **Deterministic pigeonhole lemma for Case 2.**
Fix any partial sum `v : Fin B → ℤ` and any witness coordinate `w₀` with `2c < |w₀| ≤ q / 2`.
At most ONE row `r ∈ Fin B` can keep every coordinate of `v + s · w₀ · eᵣ` within `≤ c` mod `q`
(even if the sign `s ∈ {-1, 1}` is allowed to vary freely with `r`). -/
theorem knBlock_at_most_one_row {B q : ℕ} (hq : 0 < q) (v : Fin B → ℤ) {w₀ : ℤ} {c : ℝ}
    (hw_le : |(w₀ : ℝ)| ≤ (q : ℝ) / 2) (hw_gt : 2 * c < |(w₀ : ℝ)|)
    {r₁ r₂ : Fin B} {s₁ s₂ : ℤ}
    (hs₁ : s₁ = -1 ∨ s₁ = 1)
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
  rw [abs_centeredMod_eq_of_abs_le hq hsw_le, hsw_abs] at hsub
  linarith

/-- **Case 2 per-block bound (`≤ 1 / B`).**
If coordinate `j⋆` satisfies `2c < |w j⋆| ≤ q/2`, `h j⋆` is uniform on `Fin B` and independent of
the pair `(rest_v, σ j⋆)` (where `rest_v` is the partial sum over all `j ≠ j⋆`), then the
probability that all `B` rows of the block are `≤ c` mod `q` is at most `1 / B`.
Zero conditional expectation needed: `knBlock_at_most_one_row` yields a deterministic target row
`r⋆(rest_v, σ j⋆)`, and independence of `h j⋆` gives `∑ᵣ (1/B) · Pr[r⋆ = r] = 1/B`. -/
theorem knBlock_case2_perBlock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m q : ℕ} (hq : 0 < q)
    (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ) (w : Fin m → ℤ) (j0 : Fin m) {c : ℝ}
    (hw_le : |(w j0 : ℝ)| ≤ (q : ℝ) / 2) (hw_gt : 2 * c < |(w j0 : ℝ)|)
    (hUnif : IsUniformFin (h j0) μ)
    (hSig : IsRademacherInt (σ j0) μ)
    (hRestMeas : Measurable (fun ω => fun r : Fin B =>
      ∑ j ∈ Finset.univ.erase j0, if h j ω = r then σ j ω * w j else 0))
    (hIndep : IndepFun (h j0)
      (fun ω => ((fun r : Fin B =>
        ∑ j ∈ Finset.univ.erase j0, if h j ω = r then σ j ω * w j else 0), σ j0 ω)) μ) :
    μ.real {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} ≤
      1 / (B : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos B with rfl | hBpos
  · have hempty : {ω | ∀ r : Fin 0, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} = ∅ := by
      ext ω; exact Fin.elim0 (h j0 ω)
    rw [hempty, measureReal_empty]; norm_num
  let rest : Ω → (Fin B → ℤ) := fun ω r =>
    ∑ j ∈ Finset.univ.erase j0, if h j ω = r then σ j ω * w j else 0
  let aux : Ω → (Fin B → ℤ) × ℤ := fun ω => (rest ω, σ j0 ω)
  -- Deterministic map selecting the unique row `r` that can succeed for `(v, s)`, or `⟨0, hBpos⟩`.
  let good : (Fin B → ℤ) × ℤ → Fin B → Prop := fun p r =>
    ∀ r' : Fin B, |(centeredMod q (p.1 r' + if r' = r then p.2 * w j0 else 0) : ℝ)| ≤ c
  let pick : (Fin B → ℤ) × ℤ → Fin B := fun p =>
    if hex : ∃ r : Fin B, good p r then Classical.choose hex else ⟨0, hBpos⟩
  -- Whenever all rows are `≤ c` and `σ j0 ω ∈ {-1, 1}`, we MUST have `h j0 ω = pick (aux ω)`.
  have hsub_ae : ∀ᵐ ω ∂μ,
      (∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c) →
        h j0 ω = pick (aux ω) := by
    filter_upwards [hSig.mem] with ω hσω hall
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
    exact knBlock_at_most_one_row hq (rest ω) hw_le hw_gt hσω hgood_self hgood_pick
  -- Bound the bad event by `μ.real {ω | h j0 ω = pick (aux ω)}`.
  have hstep1 : μ.real {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c} ≤
      μ.real {ω | h j0 ω = pick (aux ω)} := by
    simp only [measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hsub_ae] with ω hω hgood
    exact hω hgood
  -- Decompose `{h j0 = pick ∘ aux}` as a finite union over `r : Fin B`.
  have hunion : {ω | h j0 ω = pick (aux ω)} =
      ⋃ r : Fin B, ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r}) := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun heq => ⟨pick (aux ω), heq, rfl⟩, fun ⟨r, h1, h2⟩ => h1.trans h2.symm⟩
  -- `h j0` and `pick ∘ aux` are independent (`pick` is measurable since `(Fin B → ℤ) × ℤ` is discrete).
  have hInd_pick : IndepFun (h j0) (fun ω => pick (aux ω)) μ :=
    hIndep.comp measurable_id (Measurable.of_discrete (f := pick))
  have haux_meas : Measurable aux := hRestMeas.prodMk hSig.measurable
  have hpick_meas : Measurable (fun ω => pick (aux ω)) :=
    (Measurable.of_discrete (f := pick)).comp haux_meas
  have hsum_prob : ∑ r : Fin B, μ.real {ω | pick (aux ω) = r} = 1 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin B)))
        (fun r => {ω | pick (aux ω) = r}) := by
      intro r₁ _ r₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have huniv : (⋃ r ∈ (Finset.univ : Finset (Fin B)), {ω | pick (aux ω) = r}) = Set.univ := by
      ext ω; simp
    rw [← measureReal_biUnion_finset hdisj (fun r _ => hpick_meas (MeasurableSet.singleton r)),
      huniv, probReal_univ]
  calc μ.real {ω | ∀ r : Fin B, |(centeredMod q (knBlockCoord h σ w r ω) : ℝ)| ≤ c}
      ≤ μ.real {ω | h j0 ω = pick (aux ω)} := hstep1
    _ = μ.real (⋃ r : Fin B, ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r})) := by rw [hunion]
    _ ≤ ∑ r : Fin B, μ.real ({ω | h j0 ω = r} ∩ {ω | pick (aux ω) = r}) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ r : Fin B, μ.real {ω | h j0 ω = r} * μ.real {ω | pick (aux ω) = r} := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have h1 : {ω | h j0 ω = r} = (h j0) ⁻¹' {r} := rfl
        have h2 : {ω | pick (aux ω) = r} = (fun ω => pick (aux ω)) ⁻¹' {r} := rfl
        rw [h1, h2, measureReal_def, hInd_pick.measure_inter_preimage_eq_mul _ _
          (MeasurableSet.singleton r) (MeasurableSet.singleton r),
          ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    _ = ∑ r : Fin B, (1 / (B : ℝ)) * μ.real {ω | pick (aux ω) = r} := by
        refine Finset.sum_congr rfl fun r _ => by rw [hUnif.prob_eq r]
    _ = (1 / (B : ℝ)) * ∑ r : Fin B, μ.real {ω | pick (aux ω) = r} := by rw [← Finset.mul_sum]
    _ = 1 / (B : ℝ) := by rw [hsum_prob, mul_one]

/-- **Product over `s` independent Kane–Nelson blocks.**
If the block output vectors `b ↦ knBlockVec (h b) (σ b) w` are independent and each block lands in
a bad target set `T b ⊆ (Fin B → ℤ)` with probability `≤ p`, then all `s` blocks do with
probability `≤ p ^ s`. Used by BOTH Case 2 (`p = 1/B`) and Case 3 (`p = Fejér bound`). -/
theorem knMatrix_iInter_blocks_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ) (w : Fin m → ℤ) {p : ℝ}
    (hBlockIndep : iIndepFun (fun b : Fin s => knBlockVec (h b) (σ b) w) μ)
    {T : Fin s → Set (Fin B → ℤ)}
    (hper : ∀ b : Fin s, μ.real {ω | knBlockVec (h b) (σ b) w ω ∈ T b} ≤ p) :
    μ.real {ω | ∀ b : Fin s, knBlockVec (h b) (σ b) w ω ∈ T b} ≤ p ^ s := by
  classical
  have hset : {ω | ∀ b : Fin s, knBlockVec (h b) (σ b) w ω ∈ T b} =
      ⋂ b : Fin s, knBlockVec (h b) (σ b) w ⁻¹' T b := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_preimage]
  have hmeas : ∀ b : Fin s,
      MeasurableSet[(inferInstance : MeasurableSpace (Fin B → ℤ)).comap
        (knBlockVec (h b) (σ b) w)] (knBlockVec (h b) (σ b) w ⁻¹' T b) :=
    fun b => ⟨T b, MeasurableSet.of_discrete, rfl⟩
  have hprod : μ (⋂ b, knBlockVec (h b) (σ b) w ⁻¹' T b) =
      ∏ b, μ (knBlockVec (h b) (σ b) w ⁻¹' T b) :=
    hBlockIndep.meas_iInter hmeas
  rw [hset, measureReal_def, hprod, ENNReal.toReal_prod]
  calc ∏ b : Fin s, (μ (knBlockVec (h b) (σ b) w ⁻¹' T b)).toReal
      ≤ ∏ _b : Fin s, p :=
        Finset.prod_le_prod (fun b _ => ENNReal.toReal_nonneg) (fun b _ => hper b)
    _ = p ^ s := by simp [Finset.prod_const]

/-! ### 4. Case 3 (spread long mod-`q` witness): row-sum + Fejér kernel (0 axioms!) -/

/-- **Block row-sum identity.** Summing all `B` rows of a Kane–Nelson block cancels the hash `h`
completely and recovers the dense Rademacher inner product `∑ⱼ σⱼ wⱼ`. -/
theorem knBlock_rowSum_eq {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (ω : Ω) :
    ∑ r : Fin B, knBlockCoord h σ w r ω = ∑ j : Fin m, σ j ω * w j := by
  unfold knBlockCoord
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Cauchy–Schwarz lift for modular row-sums:
`|centeredMod q (∑ r, z r)| ≤ √B · l2Norm (centeredMod q ∘ z)`. -/
theorem abs_centeredMod_sum_le_sqrt_mul_l2Norm {B q : ℕ} (hq : 0 < q) (z : Fin B → ℤ) :
    |(centeredMod q (∑ r : Fin B, z r) : ℝ)| ≤
      Real.sqrt (B : ℝ) * l2Norm (fun r => centeredMod q (z r)) := by
  have htri := abs_centeredMod_sum_le hq Finset.univ z
  have hcs : (∑ r : Fin B, |(centeredMod q (z r) : ℝ)|) ^ 2 ≤
      (B : ℝ) * sqNorm (fun r => centeredMod q (z r)) := by
    let f : Fin B → ℝ := fun r => |(centeredMod q (z r) : ℝ)|
    have hnn : 0 ≤ ∑ r₁ : Fin B, ∑ r₂ : Fin B, (f r₁ - f r₂) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ r₁ : Fin B, ∑ r₂ : Fin B, (f r₁ - f r₂) ^ 2 =
        2 * (B : ℝ) * (∑ r : Fin B, f r ^ 2) - 2 * (∑ r : Fin B, f r) ^ 2 := by
      have hterm : ∀ r₁ r₂ : Fin B, (f r₁ - f r₂) ^ 2 = f r₁ ^ 2 - 2 * (f r₁ * f r₂) + f r₂ ^ 2 :=
        fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    have hsq : ∑ r : Fin B, f r ^ 2 = sqNorm (fun r => centeredMod q (z r)) := by
      unfold sqNorm; exact Finset.sum_congr rfl fun r _ => sq_abs _
    rw [hsq] at hexp
    change (∑ r : Fin B, f r) ^ 2 ≤ (B : ℝ) * sqNorm (fun r => centeredMod q (z r))
    linarith [hnn, hexp]
  have hsqrt : ∑ r : Fin B, |(centeredMod q (z r) : ℝ)| ≤
      Real.sqrt (B : ℝ) * l2Norm (fun r => centeredMod q (z r)) := by
    have hnn : 0 ≤ ∑ r : Fin B, |(centeredMod q (z r) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [← Real.sqrt_sq hnn, l2Norm, ← Real.sqrt_mul (Nat.cast_nonneg B)]
    exact Real.sqrt_le_sqrt hcs
  exact htri.trans hsqrt

/-- **Case 3 per-block Fejér bound (0 axioms, CLT-free).**
For any block `(h, σ)` with independent Rademacher signs `σ`, any `0 < L`, `0 < q`, and any
spread witness `w` satisfying `2π L |wⱼ| / q ≤ π / 2` (i.e. `|wⱼ| ≤ q / (4L)`) and
`2π L (√B · c) / q < π / 2`:
`Pr[‖J⁽ᵇ⁾ w mod q‖₂ ≤ c] ≤ (1 + (2/L) ∑_{u=1}^{L-1} (L - u) exp(-2π² u² ‖w‖₂² / q²)) / (L cos²(2π L √B c / q))`. -/
theorem knBlock_case3_perBlock {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m L q : ℕ} (hL : 0 < L) (hq : 0 < q)
    (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ) (w : Fin m → ℤ) {c : ℝ} (hc : 0 ≤ c)
    (hSig : ∀ j : Fin m, IsRademacherInt (σ j) μ)
    (hSigIndep : iIndepFun (fun j : Fin m => fun ω => (σ j ω : ℝ)) μ)
    (hw_inf : ∀ j : Fin m, 2 * Real.pi * (L : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2)
    (hsmall : 2 * Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ) < Real.pi / 2) :
    μ.real {ω | knBlockModL2Norm h σ w q ω ≤ c} ≤
      (1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
      ((L : ℝ) * Real.cos (2 * Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ)) ^ 2) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  let S : Ω → ℤ := fun ω => ∑ j : Fin m, σ j ω * w j
  have hSmeas : Measurable S :=
    Finset.measurable_sum Finset.univ fun j _ => (hSig j).measurable.mul_const (w j)
  -- Step 1: reduce `knBlockModL2Norm ≤ c` to `|centeredMod q S| ≤ √B · c`.
  have hsub : {ω | knBlockModL2Norm h σ w q ω ≤ c} ⊆
      {ω | |(centeredMod q (S ω) : ℝ)| ≤ Real.sqrt (B : ℝ) * c} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hrow : S ω = ∑ r : Fin B, knBlockCoord h σ w r ω := (knBlock_rowSum_eq h σ w ω).symm
    rw [hrow]
    exact (abs_centeredMod_sum_le_sqrt_mul_l2Norm hq (fun r => knBlockCoord h σ w r ω)).trans
      (mul_le_mul_of_nonneg_left hω (Real.sqrt_nonneg _))
  -- Step 2: apply the Fejér Markov bound to `S`.
  have hmarkov := Analytic.measureReal_centeredMod_le_of_fejer (μ := μ) hSmeas.aemeasurable hL hq hsmall
  -- Step 3: evaluate `∫ fejerKernel L (2π S / q) dμ` via `fejerKernel_eq_cos_sum` + product formula.
  have hcos_bound : ∀ u ∈ Finset.Ico 1 L,
      ∫ ω, Real.cos ((u : ℝ) * (2 * Real.pi * (S ω : ℝ) / (q : ℝ))) ∂μ ≤
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
    intro u hu
    have huL : (u : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Finset.mem_Ico.mp hu).2.le
    let X : Fin m → Ω → ℝ := fun j ω =>
      (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * (σ j ω : ℝ)
    have hXindep : iIndepFun X μ :=
      hSigIndep.comp (fun j (x : ℝ) => (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) * x)
        (fun j => measurable_const.mul measurable_id)
    have hXmeas : ∀ j, Measurable (X j) := fun j =>
      measurable_const.mul (measurable_from_top.comp (hSig j).measurable)
    have hXsin : ∀ j, ∫ ω, Real.sin (X j ω) ∂μ = 0 := fun j => (hSig j).integral_sin _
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
        Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) := fun j => (hSig j).integral_cos _
    simp_rw [hfac]
    -- Each factor is nonnegative and `≤ exp(-2π² u² wⱼ² / q²)` since `|2π u wⱼ / q| ≤ π / 2`.
    have hθ_le : ∀ j : Fin m,
        |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| ≤ Real.pi / 2 := by
      intro j
      have h1 : |2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)| =
          2 * Real.pi * (u : ℝ) * |(w j : ℝ)| / (q : ℝ) := by
        rw [abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
          abs_of_nonneg Real.pi_pos.le,
          abs_of_nonneg (Nat.cast_nonneg u),
          abs_of_nonneg hqpos.le]
      rw [h1]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left huL (by positivity : (0 : ℝ) ≤ 2 * Real.pi))
          (abs_nonneg _)) hqpos.le).trans (hw_inf j)
    calc ∏ j : Fin m, Real.cos (2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ))
        ≤ ∏ j : Fin m, Real.exp (-((2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2)) := by
          refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
          · exact Real.cos_nonneg_of_mem_Icc (abs_le.mp (hθ_le j))
          · exact Analytic.cos_le_exp_neg_sq_div_two (hθ_le j)
      _ = Real.exp (∑ j : Fin m, -((2 * Real.pi * (u : ℝ) * (w j : ℝ) / (q : ℝ)) ^ 2 / 2)) := by
          rw [Real.exp_sum]
      _ = Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
          congr 1
          unfold sqNorm
          rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Integrate `fejerKernel_eq_cos_sum` term by term.
  have hint_fejer : ∫ ω, Analytic.fejerKernel L (2 * Real.pi * (S ω : ℝ) / (q : ℝ)) ∂μ ≤
      1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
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
          Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) := by
      refine Finset.sum_le_sum fun u hu => ?_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hcos_bound u hu) (Nat.cast_nonneg _)
    nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLpos.le, hsum_le]
  have harg_nn : 0 ≤ 2 * Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ) := by positivity
  have hcos_pos : 0 < Real.cos (2 * Real.pi * (L : ℝ) * (Real.sqrt (B : ℝ) * c) / (q : ℝ)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, harg_nn], hsmall⟩
  exact (measureReal_mono hsub).trans (hmarkov.trans
    (div_le_div_of_nonneg_right hint_fejer (by positivity)))

/-! ### 5. Case 1 core: no-wrap bridge, simplex bound, and Rolle's quartic majorant -/

/-- **Case 1 no-wrap bridge.** If the unreduced integer vector `z` has `‖z‖₂ < q / 2`, then every
coordinate satisfies `|zᵢ| < q / 2`, so `centeredMod q` acts as the identity and
`l2Norm (centeredMod q ∘ z) = l2Norm z`. -/
theorem l2Norm_centeredMod_eq_of_lt_half_q {k q : ℕ} (hq : 0 < q) (z : Fin k → ℤ)
    (hlt : l2Norm z < (q : ℝ) / 2) :
    l2Norm (fun i => centeredMod q (z i)) = l2Norm z := by
  have hcoord : ∀ i : Fin k, centeredMod q (z i) = z i := by
    intro i
    have hi : |(z i : ℝ)| ≤ l2Norm z := abs_coord_le_of_l2Norm_le (l2Norm_nonneg z) le_rfl i
    exact centeredMod_eq_self_of_abs_lt hq (hi.trans_lt hlt)
  simp only [hcoord]

/-- **Simplex 4th-moment bound (`S₄² - S₈ ≤ (1 - S₄) / 4`).**
For any probability weights `xᵢ ≥ 0`, `∑ xᵢ = 1`, we have `xᵢ xⱼ ≤ 1/4` for every `i ≠ j`
(since `xᵢ + xⱼ ≤ 1`), so `(∑ xᵢ²)² - ∑ xᵢ⁴ = ∑_{i≠j} xᵢ² xⱼ² ≤ (1/4) ∑_{i≠j} xᵢ xⱼ = (1 - ∑ xᵢ²)/4`.
This controls the leading `O(1/B)` term of `E[(Y_b(w) - 1)⁴]` uniformly over all unit vectors `w`. -/
theorem simplex_S4_sq_sub_S8_le_quarter {m : ℕ} (x : Fin m → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∑ i : Fin m, x i = 1) :
    (∑ i : Fin m, x i ^ 2) ^ 2 - ∑ i : Fin m, x i ^ 4 ≤ (1 - ∑ i : Fin m, x i ^ 2) / 4 := by
  have h1 : (∑ i : Fin m, x i ^ 2) ^ 2 - ∑ i : Fin m, x i ^ 4 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i ^ 2 * x j ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, x i ^ 2 * x j ^ 2 =
        (∑ i : Fin m, x i ^ 4) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i ^ 2 * x j ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    linarith
  have h2 : 1 - ∑ i : Fin m, x i ^ 2 =
      ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j := by
    have hsq1 : (1 : ℝ) = (∑ i : Fin m, x i) ^ 2 := by rw [hx1]; norm_num
    rw [hsq1, sq, Finset.sum_mul_sum]
    have hsplit : ∑ i : Fin m, ∑ j : Fin m, x i * x j =
        (∑ i : Fin m, x i ^ 2) + ∑ i : Fin m, ∑ j ∈ Finset.univ.erase i, x i * x j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      ring
    linarith
  rw [h1, h2, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun j hj => ?_
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hpair : x i + x j ≤ 1 := by
    have hsub : ({i, j} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => hx0 k)
    rw [Finset.sum_pair hne.symm, hx1] at hle
    exact hle
  have hprod_le : x i * x j ≤ 1 / 4 := by
    have hsq_le : (x i + x j) ^ 2 ≤ 1 := by nlinarith [hx0 i, hx0 j, hpair]
    nlinarith [sq_nonneg (x i - x j), hsq_le]
  have hprod_nn : 0 ≤ x i * x j := mul_nonneg (hx0 i) (hx0 j)
  nlinarith [sq_nonneg (x i * x j)]

/-- Helper for Rolle's theorem: if `d0' = d1`, `d1' = d2`, `d0 p = 0`, `d1 p = 0`, `d2 p ≠ 0`, and
`d0 > 0` on `(p, p + rad)`, then `d0` is also strictly positive at some point in `(p - δ, p)`. -/
private theorem local_same_sign_of_deriv2 {d0 d1 d2 : ℝ → ℝ}
    (hd0 : ∀ t, HasDerivAt d0 (d1 t) t) (hd1 : ∀ t, HasDerivAt d1 (d2 t) t)
    {p rad δ : ℝ} (hrad : 0 < rad) (hδ : 0 < δ)
    (hp0 : d0 p = 0) (hp1 : d1 p = 0) (hp2 : d2 p ≠ 0)
    (hright : ∀ t, p < t → t < p + rad → 0 < d0 t) :
    ∃ t, p - δ < t ∧ t < p ∧ 0 < d0 t := by
  have hd2_pos : 0 < d2 p := by
    rcases lt_or_gt_of_ne hp2 with hneg | hpos
    · exfalso
      have hlim := (hd1 p).tendsto_slope_zero_right
      have hlt0 : {h : ℝ | h⁻¹ • (d1 (p + h) - d1 p) < 0} ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        hlim.eventually (Iio_mem_nhds hneg)
      rw [Metric.mem_nhdsWithin_iff] at hlt0
      obtain ⟨ε, hε, hbody⟩ := hlt0
      let t₁ := p + min (ε / 2) (rad / 2)
      have ht1p : p < t₁ := by dsimp [t₁]; linarith [lt_min (half_pos hε) (half_pos hrad)]
      have ht1_1 : t₁ < p + rad := by dsimp [t₁]; linarith [min_le_right (ε / 2) (rad / 2)]
      have hpos_d0 : 0 < d0 t₁ := hright t₁ ht1p ht1_1
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d0 d1 ht1p
        (fun t _ => (hd0 t).continuousAt.continuousWithinAt) (fun t _ => hd0 t)
      have hξp : 0 < ξ - p := sub_pos.mpr hξ.1
      have hξ_mem : ξ - p ∈ Metric.ball (0 : ℝ) ε ∩ Set.Ioi 0 := by
        refine ⟨?_, hξp⟩
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hξp]
        linarith [hξ.2, min_le_left (ε / 2) (rad / 2)]
      have hξ_prod : (ξ - p)⁻¹ * d1 ξ < 0 := by
        have h := hbody hξ_mem
        simp only [Set.mem_setOf_eq, smul_eq_mul, add_sub_cancel, hp1, sub_zero] at h
        exact h
      have hξ_neg : d1 ξ < 0 := by
        have hinv : 0 < (ξ - p)⁻¹ := inv_pos.mpr hξp
        nlinarith
      have hslope_pos : 0 < (d0 t₁ - d0 p) / (t₁ - p) := by
        rw [hp0, sub_zero]; exact div_pos hpos_d0 (sub_pos.mpr ht1p)
      linarith
    · exact hpos
  have hlim := (hd1 p).tendsto_slope_zero_left
  have hgt0 : {h : ℝ | 0 < h⁻¹ • (d1 (p + h) - d1 p)} ∈ nhdsWithin (0 : ℝ) (Set.Iio 0) :=
    hlim.eventually (Ioi_mem_nhds hd2_pos)
  rw [Metric.mem_nhdsWithin_iff] at hgt0
  obtain ⟨ε, hε, hbody⟩ := hgt0
  let s := p - min (δ / 2) (ε / 2)
  have hsp : s < p := by dsimp [s]; linarith [lt_min (half_pos hδ) (half_pos hε)]
  have hs_gt : p - δ < s := by dsimp [s]; linarith [min_le_left (δ / 2) (ε / 2)]
  refine ⟨s, hs_gt, hsp, ?_⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope d0 d1 hsp
    (fun t _ => (hd0 t).continuousAt.continuousWithinAt) (fun t _ => hd0 t)
  have hξp : ξ - p < 0 := sub_neg.mpr hξ.2
  have hξ_mem : ξ - p ∈ Metric.ball (0 : ℝ) ε ∩ Set.Iio 0 := by
    refine ⟨?_, hξp⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hξp]
    linarith [hξ.1, min_le_right (δ / 2) (ε / 2)]
  have hξ_prod : 0 < (ξ - p)⁻¹ * d1 ξ := by
    have h := hbody hξ_mem
    simp only [Set.mem_setOf_eq, smul_eq_mul, add_sub_cancel, hp1, sub_zero] at h
    exact h
  have hξ_neg : d1 ξ < 0 := by
    have hinv : (ξ - p)⁻¹ < 0 := inv_lt_zero.mpr hξp
    nlinarith
  have hnum_neg : d0 p - d0 s < 0 := by
    have hdiv : (d0 p - d0 s) / (p - s) < 0 := by linarith
    have hps : 0 < p - s := sub_pos.mpr hsp
    exact (div_neg_iff.mp hdiv).resolve_left (fun hc => by linarith [hc.2]) |>.1
  linarith [hp0]

/-- **Quartic Hermite majorant (`Q(y) ≥ exp(-λy)` on `[0, ∞)` via Rolle's theorem).**
If `Q(y) = c₀ + c₁ y + c₂ y² + c₃ y³ + c₄ y⁴` has `c₄ > 0` and interpolates `e^{-λy}` (`λ > 0`) at
`0` (value) and at `0 < a < b` (value and first derivative), then `exp(-λy) ≤ Q(y)` for all `y ≥ 0`.
Proof: `d(y) = Q(y) - exp(-λy)` has `d⁽⁵⁾(y) = +λ⁵ exp(-λy) > 0` everywhere, so repeated Rolle's
theorem caps the zeros of `d` (counting double roots at `a, b`); any point `y > 0` with `d(y) < 0`
creates a 6th zero of `d` (hence a zero of `d⁽⁵⁾`), contradiction. -/
theorem quartic_majorant_ge_exp_neg {lam a b c₀ c₁ c₂ c₃ c₄ : ℝ}
    (hlam : 0 < lam) (ha : 0 < a) (hab : a < b) (hc4 : 0 < c₄)
    (h0 : c₀ = 1)
    (ha_val : c₀ + c₁ * a + c₂ * a ^ 2 + c₃ * a ^ 3 + c₄ * a ^ 4 = Real.exp (-lam * a))
    (ha_der : c₁ + 2 * c₂ * a + 3 * c₃ * a ^ 2 + 4 * c₄ * a ^ 3 = -lam * Real.exp (-lam * a))
    (hb_val : c₀ + c₁ * b + c₂ * b ^ 2 + c₃ * b ^ 3 + c₄ * b ^ 4 = Real.exp (-lam * b))
    (hb_der : c₁ + 2 * c₂ * b + 3 * c₃ * b ^ 2 + 4 * c₄ * b ^ 3 = -lam * Real.exp (-lam * b))
    {y : ℝ} (hy : 0 ≤ y) :
    Real.exp (-lam * y) ≤ c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 := by
  let d0 : ℝ → ℝ := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₃ * t ^ 3 + c₄ * t ^ 4 - Real.exp (-lam * t)
  let d1 : ℝ → ℝ := fun t => c₁ + 2 * c₂ * t + 3 * c₃ * t ^ 2 + 4 * c₄ * t ^ 3 + lam * Real.exp (-lam * t)
  let d2 : ℝ → ℝ := fun t => 2 * c₂ + 6 * c₃ * t + 12 * c₄ * t ^ 2 - lam ^ 2 * Real.exp (-lam * t)
  let d3 : ℝ → ℝ := fun t => 6 * c₃ + 24 * c₄ * t + lam ^ 3 * Real.exp (-lam * t)
  let d4 : ℝ → ℝ := fun t => 24 * c₄ - lam ^ 4 * Real.exp (-lam * t)
  have hexp_deriv : ∀ t : ℝ, HasDerivAt (fun z => Real.exp (-lam * z)) (-lam * Real.exp (-lam * t)) t := by
    intro t
    have hlin : HasDerivAt (fun z : ℝ => -lam * z) (-lam) t :=
      ((hasDerivAt_id t).const_mul (-lam)).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hd0 : ∀ t, HasDerivAt d0 (d1 t) t := by
    intro t
    have p1 := (hasDerivAt_const t c₀).add ((hasDerivAt_id t).const_mul c₁)
    have p2 := p1.add ((hasDerivAt_pow 2 t).const_mul c₂)
    have p3 := p2.add ((hasDerivAt_pow 3 t).const_mul c₃)
    have p4 := p3.add ((hasDerivAt_pow 4 t).const_mul c₄)
    exact (p4.sub (hexp_deriv t)).congr_deriv (by simp only [d1]; norm_num; ring)
  have hd1 : ∀ t, HasDerivAt d1 (d2 t) t := by
    intro t
    have p1 := (hasDerivAt_const t c₁).add ((hasDerivAt_id t).const_mul (2 * c₂))
    have p2 := p1.add ((hasDerivAt_pow 2 t).const_mul (3 * c₃))
    have p3 := p2.add ((hasDerivAt_pow 3 t).const_mul (4 * c₄))
    exact (p3.add ((hexp_deriv t).const_mul lam)).congr_deriv (by simp only [d2]; norm_num; ring)
  have hd2 : ∀ t, HasDerivAt d2 (d3 t) t := by
    intro t
    have p1 := (hasDerivAt_const t (2 * c₂)).add ((hasDerivAt_id t).const_mul (6 * c₃))
    have p2 := p1.add ((hasDerivAt_pow 2 t).const_mul (12 * c₄))
    exact (p2.sub ((hexp_deriv t).const_mul (lam ^ 2))).congr_deriv (by simp only [d3]; norm_num; ring)
  have hd3 : ∀ t, HasDerivAt d3 (d4 t) t := by
    intro t
    have p1 := (hasDerivAt_const t (6 * c₃)).add ((hasDerivAt_id t).const_mul (24 * c₄))
    exact (p1.add ((hexp_deriv t).const_mul (lam ^ 3))).congr_deriv (by simp only [d4]; ring)
  have hd4_strict : StrictMono d4 := by
    intro u v huv
    simp only [d4]
    have hlt : Real.exp (-lam * v) < Real.exp (-lam * u) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    have hpow : 0 < lam ^ 4 := by positivity
    nlinarith
  have rolle : ∀ (f f' : ℝ → ℝ), (∀ t, HasDerivAt f (f' t) t) →
      ∀ u v : ℝ, u < v → f u = 0 → f v = 0 → ∃ ξ, u < ξ ∧ ξ < v ∧ f' ξ = 0 := by
    intro f f' hf u v huv hfu hfv
    obtain ⟨ξ, hξ, hderiv⟩ := exists_deriv_eq_zero huv
      (fun t _ => (hf t).continuousAt.continuousWithinAt) (hfu.trans hfv.symm)
    exact ⟨ξ, hξ.1, hξ.2, by rwa [(hf ξ).deriv] at hderiv⟩
  have no_two_d4 : ∀ u v, u < v → d4 u = 0 → d4 v = 0 → False := fun u v huv hu hv =>
    (hd4_strict huv).ne (hu.trans hv.symm)
  have no_three_d3 : ∀ t₁ t₂ t₃, t₁ < t₂ → t₂ < t₃ →
      d3 t₁ = 0 → d3 t₂ = 0 → d3 t₃ = 0 → False := by
    intro t₁ t₂ t₃ h12 h23 hz1 hz2 hz3
    obtain ⟨u, _, hu2, hdu⟩ := rolle d3 d4 hd3 t₁ t₂ h12 hz1 hz2
    obtain ⟨v, hv2, _, hdv⟩ := rolle d3 d4 hd3 t₂ t₃ h23 hz2 hz3
    exact no_two_d4 u v (hu2.trans hv2) hdu hdv
  have no_four_d2 : ∀ t₁ t₂ t₃ t₄, t₁ < t₂ → t₂ < t₃ → t₃ < t₄ →
      d2 t₁ = 0 → d2 t₂ = 0 → d2 t₃ = 0 → d2 t₄ = 0 → False := by
    intro t₁ t₂ t₃ t₄ h12 h23 h34 hz1 hz2 hz3 hz4
    obtain ⟨u₁, _, hu12, hdu1⟩ := rolle d2 d3 hd2 t₁ t₂ h12 hz1 hz2
    obtain ⟨u₂, hu21, hu22, hdu2⟩ := rolle d2 d3 hd2 t₂ t₃ h23 hz2 hz3
    obtain ⟨u₃, hu31, _, hdu3⟩ := rolle d2 d3 hd2 t₃ t₄ h34 hz3 hz4
    exact no_three_d3 u₁ u₂ u₃ (hu12.trans hu21) (hu22.trans hu31) hdu1 hdu2 hdu3
  have no_five_d1 : ∀ t₁ t₂ t₃ t₄ t₅, t₁ < t₂ → t₂ < t₃ → t₃ < t₄ → t₄ < t₅ →
      d1 t₁ = 0 → d1 t₂ = 0 → d1 t₃ = 0 → d1 t₄ = 0 → d1 t₅ = 0 → False := by
    intro t₁ t₂ t₃ t₄ t₅ h12 h23 h34 h45 hz1 hz2 hz3 hz4 hz5
    obtain ⟨u₁, _, hu12, hdu1⟩ := rolle d1 d2 hd1 t₁ t₂ h12 hz1 hz2
    obtain ⟨u₂, hu21, hu22, hdu2⟩ := rolle d1 d2 hd1 t₂ t₃ h23 hz2 hz3
    obtain ⟨u₃, hu31, hu32, hdu3⟩ := rolle d1 d2 hd1 t₃ t₄ h34 hz3 hz4
    obtain ⟨u₄, hu41, _, hdu4⟩ := rolle d1 d2 hd1 t₄ t₅ h45 hz4 hz5
    exact no_four_d2 u₁ u₂ u₃ u₄ (hu12.trans hu21) (hu22.trans hu31) (hu32.trans hu41)
      hdu1 hdu2 hdu3 hdu4
  have hz0 : d0 0 = 0 := by simp only [d0, h0]; norm_num
  have hza : d0 a = 0 := by simp only [d0, ha_val, sub_self]
  have hzb : d0 b = 0 := by simp only [d0, hb_val, sub_self]
  have hd1a : d1 a = 0 := by simp only [d1, ha_der]; ring
  have hd1b : d1 b = 0 := by simp only [d1, hb_der]; ring
  have no_extra_zero : ∀ z : ℝ, 0 < z → z ≠ a → z ≠ b → d0 z ≠ 0 := by
    intro z hz0' hza' hzb' hdz
    rcases lt_or_gt_of_ne hza' with hlt_a | hgt_a
    · obtain ⟨r₁, _, hr1z, hdr1⟩ := rolle d0 d1 hd0 0 z hz0' hz0 hdz
      obtain ⟨r₂, hr2z, hr2a, hdr2⟩ := rolle d0 d1 hd0 z a hlt_a hdz hza
      obtain ⟨r₃, hr3a, hr3b, hdr3⟩ := rolle d0 d1 hd0 a b hab hza hzb
      exact no_five_d1 r₁ r₂ a r₃ b (hr1z.trans hr2z) hr2a hr3a hr3b hdr1 hdr2 hd1a hdr3 hd1b
    · rcases lt_or_gt_of_ne hzb' with hlt_b | hgt_b
      · obtain ⟨r₁, _, hr1a, hdr1⟩ := rolle d0 d1 hd0 0 a ha hz0 hza
        obtain ⟨r₂, hr2a, hr2z, hdr2⟩ := rolle d0 d1 hd0 a z hgt_a hza hdz
        obtain ⟨r₃, hr3z, hr3b, hdr3⟩ := rolle d0 d1 hd0 z b hlt_b hdz hzb
        exact no_five_d1 r₁ a r₂ r₃ b hr1a hr2a (hr2z.trans hr3z) hr3b hdr1 hd1a hdr2 hdr3 hd1b
      · obtain ⟨r₁, _, hr1a, hdr1⟩ := rolle d0 d1 hd0 0 a ha hz0 hza
        obtain ⟨r₂, hr2a, hr2b, hdr2⟩ := rolle d0 d1 hd0 a b hab hza hzb
        obtain ⟨r₃, hr3b, _, hdr3⟩ := rolle d0 d1 hd0 b z hgt_b hzb hdz
        exact no_five_d1 r₁ a r₂ b r₃ hr1a hr2a hr2b hr3b hdr1 hd1a hdr2 hd1b hdr3
  have hlarge_pos : ∃ M : ℝ, b < M ∧ 0 < d0 M := by
    let K : ℝ := max (b + 1) (max 1 ((|c₀| + |c₁| + |c₂| + |c₃| + 2) / c₄))
    refine ⟨K, lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_⟩
    have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hKc4 : (|c₀| + |c₁| + |c₂| + |c₃| + 2) / c₄ ≤ K :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hK0 : 0 ≤ K := by linarith
    have hexp1 : Real.exp (-lam * K) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1_K3 : (1 : ℝ) ≤ K ^ 3 := one_le_pow₀ hK1
    have hK_K3 : K ≤ K ^ 3 := by
      have : K ^ 1 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
      simpa using this
    have hK2_K3 : K ^ 2 ≤ K ^ 3 := pow_le_pow_right₀ hK1 (by norm_num)
    have hK3_nn : (0 : ℝ) ≤ K ^ 3 := pow_nonneg hK0 3
    have hc4_big : (|c₀| + |c₁| + |c₂| + |c₃| + 2) * K ^ 3 ≤ c₄ * K ^ 4 := by
      have hmul : |c₀| + |c₁| + |c₂| + |c₃| + 2 ≤ K * c₄ := (div_le_iff₀ hc4).mp hKc4
      calc (|c₀| + |c₁| + |c₂| + |c₃| + 2) * K ^ 3
          ≤ (K * c₄) * K ^ 3 := mul_le_mul_of_nonneg_right hmul hK3_nn
        _ = c₄ * K ^ 4 := by ring
    have h0b : -(|c₀| * K ^ 3) ≤ c₀ := by
      calc -(|c₀| * K ^ 3) ≤ -(|c₀| * 1) :=
            neg_le_neg (mul_le_mul_of_nonneg_left h1_K3 (abs_nonneg _))
        _ = -|c₀| := by ring
        _ ≤ c₀ := neg_abs_le c₀
    have h1b : -(|c₁| * K ^ 3) ≤ c₁ * K := by
      calc -(|c₁| * K ^ 3) ≤ -(|c₁| * K) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hK_K3 (abs_nonneg _))
        _ = -|c₁| * K := by ring
        _ ≤ c₁ * K := mul_le_mul_of_nonneg_right (neg_abs_le c₁) hK0
    have h2b : -(|c₂| * K ^ 3) ≤ c₂ * K ^ 2 := by
      calc -(|c₂| * K ^ 3) ≤ -(|c₂| * K ^ 2) :=
            neg_le_neg (mul_le_mul_of_nonneg_left hK2_K3 (abs_nonneg _))
        _ = -|c₂| * K ^ 2 := by ring
        _ ≤ c₂ * K ^ 2 := mul_le_mul_of_nonneg_right (neg_abs_le c₂) (sq_nonneg K)
    have h3b : -(|c₃| * K ^ 3) ≤ c₃ * K ^ 3 :=
      (by ring : -(|c₃| * K ^ 3) = -|c₃| * K ^ 3) ▸
        mul_le_mul_of_nonneg_right (neg_abs_le c₃) hK3_nn
    simp only [d0]
    linarith [hc4_big, h0b, h1b, h2b, h3b, hexp1, h1_K3]
  have hd2_ne : d2 a ≠ 0 ∧ d2 b ≠ 0 := by
    obtain ⟨r₁, _, hr1a, hdr1⟩ := rolle d0 d1 hd0 0 a ha hz0 hza
    obtain ⟨r₂, hr2a, hr2b, hdr2⟩ := rolle d0 d1 hd0 a b hab hza hzb
    obtain ⟨q₁, _, hq1a, hdq1⟩ := rolle d1 d2 hd1 r₁ a hr1a hdr1 hd1a
    obtain ⟨q₂, hq2a, hq2r, hdq2⟩ := rolle d1 d2 hd1 a r₂ hr2a hd1a hdr2
    obtain ⟨q₃, hq3r, hq3b, hdq3⟩ := rolle d1 d2 hd1 r₂ b hr2b hdr2 hd1b
    exact ⟨fun ha2 => no_four_d2 q₁ a q₂ q₃ hq1a hq2a (hq2r.trans hq3r) hdq1 ha2 hdq2 hdq3,
           fun hb2 => no_four_d2 q₁ q₂ q₃ b (hq1a.trans hq2a) (hq2r.trans hq3r) hq3b hdq1 hdq2 hdq3 hb2⟩
  have hd0_cont : Continuous d0 := continuous_iff_continuousAt.mpr fun t => (hd0 t).continuousAt
  have hgt_b_pos : ∀ t, b < t → 0 < d0 t := by
    intro t ht
    obtain ⟨M, hMb, hMpos⟩ := hlarge_pos
    by_contra hle
    push Not at hle
    have hlt : d0 t < 0 := lt_of_le_of_ne hle (no_extra_zero t (ha.trans (hab.trans ht))
      (ne_of_gt (hab.trans ht)) (ne_of_gt ht))
    rcases lt_trichotomy t M with htM | rfl | hMt
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc htM.le hd0_cont.continuousOn ⟨hlt.le, hMpos.le⟩
      exact no_extra_zero z (ha.trans (hab.trans (ht.trans_le hz.1)))
        (ne_of_gt (hab.trans (ht.trans_le hz.1))) (ne_of_gt (ht.trans_le hz.1)) hdz
    · linarith
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc' hMt.le hd0_cont.continuousOn ⟨hlt.le, hMpos.le⟩
      exact no_extra_zero z (ha.trans (hab.trans (hMb.trans_le hz.1)))
        (ne_of_gt (hab.trans (hMb.trans_le hz.1))) (ne_of_gt (hMb.trans_le hz.1)) hdz
  have hmid_pos : ∀ t, a < t → t < b → 0 < d0 t := by
    obtain ⟨t₀, ht0_gt, ht0_lt, ht0_pos⟩ :=
      local_same_sign_of_deriv2 hd0 hd1 zero_lt_one (sub_pos.mpr hab) hzb hd1b hd2_ne.2
        (fun t ht _ => hgt_b_pos t ht)
    have ht0_a : a < t₀ := by linarith
    intro t hta htb
    by_contra hle
    push Not at hle
    have hlt : d0 t < 0 := lt_of_le_of_ne hle (no_extra_zero t (ha.trans hta)
      (ne_of_gt hta) (ne_of_lt htb))
    rcases lt_trichotomy t t₀ with htt | rfl | htt
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc htt.le hd0_cont.continuousOn ⟨hlt.le, ht0_pos.le⟩
      exact no_extra_zero z (ha.trans (hta.trans_le hz.1))
        (ne_of_gt (hta.trans_le hz.1)) (ne_of_lt (hz.2.trans_lt ht0_lt)) hdz
    · linarith
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc' htt.le hd0_cont.continuousOn ⟨hlt.le, ht0_pos.le⟩
      exact no_extra_zero z (ha.trans (ht0_a.trans_le hz.1))
        (ne_of_gt (ht0_a.trans_le hz.1)) (ne_of_lt (hz.2.trans_lt htb)) hdz
  have hlo_pos : ∀ t, 0 < t → t < a → 0 < d0 t := by
    obtain ⟨t₀, ht0_gt, ht0_lt, ht0_pos⟩ :=
      local_same_sign_of_deriv2 hd0 hd1 (sub_pos.mpr hab) ha hza hd1a hd2_ne.1
        (fun t ht1 ht2 => hmid_pos t ht1 (by linarith))
    have ht0_0 : 0 < t₀ := by linarith
    intro t ht0 hta
    by_contra hle
    push Not at hle
    have hlt : d0 t < 0 := lt_of_le_of_ne hle (no_extra_zero t ht0
      (ne_of_lt hta) (ne_of_lt (hta.trans hab)))
    rcases lt_trichotomy t t₀ with htt | rfl | htt
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc htt.le hd0_cont.continuousOn ⟨hlt.le, ht0_pos.le⟩
      exact no_extra_zero z (ht0.trans_le hz.1)
        (ne_of_lt (hz.2.trans_lt ht0_lt)) (ne_of_lt ((hz.2.trans_lt ht0_lt).trans hab)) hdz
    · linarith
    · obtain ⟨z, hz, hdz⟩ := intermediate_value_Icc' htt.le hd0_cont.continuousOn ⟨hlt.le, ht0_pos.le⟩
      exact no_extra_zero z (ht0_0.trans_le hz.1)
        (ne_of_lt (hz.2.trans_lt hta)) (ne_of_lt ((hz.2.trans_lt hta).trans hab)) hdz
  have hd0_nonneg : 0 ≤ d0 y := by
    rcases eq_or_lt_of_le hy with rfl | hy0
    · linarith [hz0]
    · rcases lt_trichotomy y a with hya | rfl | hya
      · exact (hlo_pos y hy0 hya).le
      · linarith [hza]
      · rcases lt_trichotomy y b with hyb | rfl | hyb
        · exact (hmid_pos y hya hyb).le
        · linarith [hzb]
        · exact (hgt_b_pos y hyb).le
  simp only [d0] at hd0_nonneg
  linarith

end Talon.KaneNelson
