/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.KaneNelson

/-!
# Exact central moments of a Kane–Nelson block (0 axioms)

For a single Kane–Nelson block `(h, σ)` of `B > 0` buckets on width `m` and real weight vector
`w : Fin m → ℝ`, let
* `Y = knBlockEnergy h σ w = ∑ r : Fin B, (∑ j, 𝟙{h j = r} σ j w j)²`
* `S₂ = ∑ j, w j ^ 2`, `S₄ = ∑ j, w j ^ 4`, `S₈ = ∑ j, w j ^ 8`
* `Δ = Y - S₂ = 2 ∑_{i < j} 𝟙{h i = h j} σ i σ j w i w j`

We prove elementary, 0-axiom formulas and universal simplex bounds for the first four central
moments of `Y`:
1. **Mean:** `E[Y] = S₂` (`knBlockEnergy_integral`), i.e. `E[Δ] = 0` (`knDelta_integral`).
2. **2nd central moment:** `E[Δ²] = (2 / B) · (S₂² - S₄)` (`knDelta_sq_integral`).
3. **3rd central moment:** `0 ≤ E[Δ³] ≤ (8 / B²) · S₂ · (S₂² - S₄)` (`knDelta_cube_integral_nonneg`,
   `knDelta_cube_integral_le`).
4. **4th central moment:**
   `E[Δ⁴] ≤ (8 / B) · (S₄² - S₈) + (12 / B² + 48 / B³) · (S₂² - S₄)²`
   (`knDelta_fourth_integral_le`), using the key observation that ANY two distinct unordered
   edges `e ≠ f` (whether vertex-disjoint or sharing one vertex!) have hash-collision
   expectation `E[𝟙{h e.1 = h e.2} · 𝟙{h f.1 = h f.2}] = 1 / B²`.
5. **Simplex bound:** `S₄² - S₈ ≤ S₄ (1 - S₄) / 2 ≤ 1 / 8`
   (`simplex_S4_sq_sub_S8_le_half_mul`, `simplex_S4_sq_sub_S8_le_eighth`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.KaneNelson

/-! ### 1. Block independence structure and real-weighted block energy -/

/-- A single independent Kane–Nelson block `(h, σ)` of `B` buckets on width `m`:
each `h j` is uniform on `Fin B`, each `σ j` is Rademacher on `{-1, 1}`, the hashes are
mutually independent, the signs are mutually independent, and the hash tuple is independent
of the sign tuple. -/
structure IsKNBlock {Ω : Type*} [MeasurableSpace Ω] {B m : ℕ}
    (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ) (μ : Measure Ω) : Prop where
  hash_unif : ∀ j : Fin m, IsUniformFin (h j) μ
  sign_rad : ∀ j : Fin m, IsRademacherInt (σ j) μ
  hash_indep : iIndepFun h μ
  sign_indep : iIndepFun σ μ
  hash_sign_indep : IndepFun (fun ω j => h j ω) (fun ω j => σ j ω) μ

/-- Real-weighted output coordinate `r ∈ Fin B` of a Kane–Nelson block. -/
def knBlockCoordR {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℝ) (r : Fin B) (ω : Ω) : ℝ :=
  ∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0

/-- Squared ℓ₂ energy `Y = ∑_{r : Fin B} (J⁽ᵇ⁾ w)ᵣ²` of a real-weighted Kane–Nelson block. -/
def knBlockEnergy {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℝ) (ω : Ω) : ℝ :=
  ∑ r : Fin B, (knBlockCoordR h σ w r ω) ^ 2

/-- For integer weights `w : Fin m → ℤ`, `knBlockCoordR` agrees with `(knBlockCoord : ℝ)`. -/
theorem knBlockCoordR_intCast {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℤ) (r : Fin B) (ω : Ω) :
    knBlockCoordR h σ (fun j => (w j : ℝ)) r ω = (knBlockCoord h σ w r ω : ℝ) := by
  simp only [knBlockCoordR, knBlockCoord, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- For integer weights `w : Fin m → ℤ`, `knBlockEnergy` equals `sqNorm (knBlockVec h σ w ω)`. -/
theorem knBlockEnergy_intCast {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℤ) (ω : Ω) :
    knBlockEnergy h σ (fun j => (w j : ℝ)) ω = sqNorm (knBlockVec h σ w ω) := by
  simp only [knBlockEnergy, sqNorm, knBlockVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [knBlockCoordR_intCast]

/-- Scaling invariance: `knBlockEnergy h σ (c • w) = c² · knBlockEnergy h σ w`. -/
theorem knBlockEnergy_smul {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℝ) (c : ℝ) (ω : Ω) :
    knBlockEnergy h σ (fun j => c * w j) ω = c ^ 2 * knBlockEnergy h σ w ω := by
  simp only [knBlockEnergy, knBlockCoordR]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hsum : (∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * (c * w j) else 0) =
      c * (∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [hsum, mul_pow]

/-- The set of unordered edges `{(i, j) : Fin m × Fin m | i < j}`. -/
def upperPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2

@[simp]
theorem mem_upperPairs {m : ℕ} {p : Fin m × Fin m} : p ∈ upperPairs m ↔ p.1 < p.2 := by
  simp [upperPairs]

/-- Real indicator `𝟙{h e.1 = h e.2}` for an edge `e`. -/
def hashInd {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (e : Fin m × Fin m) (ω : Ω) : ℝ :=
  if h e.1 ω = h e.2 ω then 1 else 0

/-- Sign product `σ e.1 · σ e.2` for an edge `e`. -/
def signPair {Ω : Type*} {m : ℕ} (σ : Fin m → Ω → ℤ) (e : Fin m × Fin m) (ω : Ω) : ℝ :=
  (σ e.1 ω : ℝ) * (σ e.2 ω : ℝ)

/-- Off-diagonal centered energy `Δ = 2 ∑_{i < j} 𝟙{h i = h j} σ i σ j w i w j`. -/
def knDelta {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B) (σ : Fin m → Ω → ℤ)
    (w : Fin m → ℝ) (ω : Ω) : ℝ :=
  2 * ∑ e ∈ upperPairs m, hashInd h e ω * signPair σ e ω * (w e.1 * w e.2)

/-- Split any double sum `∑ i, ∑ j, f (i, j)` into diagonal + upper + lower triangles. -/
private theorem sum_double_split {m : ℕ} (f : Fin m × Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, f (i, j) =
      (∑ i : Fin m, f (i, i)) +
      (∑ e ∈ upperPairs m, f e) +
      (∑ e ∈ upperPairs m, f (e.2, e.1)) := by
  have hprod : ∑ i : Fin m, ∑ j : Fin m, f (i, j) =
      ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)), f p :=
    (Finset.sum_product' (s := (Finset.univ : Finset (Fin m)))
      (t := (Finset.univ : Finset (Fin m))) (fun i j => f (i, j))).symm
  rw [hprod]
  have huniv : (Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m)) = Finset.univ := by
    ext ⟨i, j⟩; simp
  have hpart : (Finset.univ : Finset (Fin m × Fin m)) =
      (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2) ∪
      (upperPairs m ∪ Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, mem_upperPairs, true_and,
      true_iff]
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inr (Or.inl hlt)
    · exact Or.inl heq
    · exact Or.inr (Or.inr hgt)
  have hd1 : Disjoint (Finset.univ.filter fun p : Fin m × Fin m => p.1 = p.2)
      (upperPairs m ∪ Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_union, mem_upperPairs, Finset.mem_univ,
      true_and] at h1 h2
    rcases h2 with h2 | h2 <;> exact (ne_of_lt h2) (by omega)
  have hd2 : Disjoint (upperPairs m)
      (Finset.univ.filter fun p : Fin m × Fin m => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, mem_upperPairs, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  rw [huniv, hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p =
      ∑ i : Fin m, f (i, i) := by
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨heq, h₁.symm.trans (heq.trans h₂)⟩
    · intro i _; exact ⟨(i, i), by simp, rfl⟩
    · intro ⟨i, j⟩ h₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h₁
      rw [h₁]
  have hlow : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p =
      ∑ e ∈ upperPairs m, f (e.2, e.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simpa [mem_upperPairs] using hp
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq ⊢; exact ⟨heq.2, heq.1⟩
    · intro ⟨i, j⟩ he; rw [mem_upperPairs] at he; exact ⟨(j, i), by simpa using he, rfl⟩
    · intro ⟨i, j⟩ _; rfl
  rw [hdiag, hlow, add_assoc]

/-- Elementary sum identity: `2 ∑_{i < j} a i * a j = (∑ i, a i)² - ∑ i, a i ^ 2`. -/
theorem two_mul_sum_upperPairs {m : ℕ} (a : Fin m → ℝ) :
    2 * ∑ e ∈ upperPairs m, a e.1 * a e.2 = (∑ i : Fin m, a i) ^ 2 - ∑ i : Fin m, a i ^ 2 := by
  have hsq : (∑ i : Fin m, a i) ^ 2 = ∑ i : Fin m, ∑ j : Fin m, a i * a j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hsq, sum_double_split (fun p => a p.1 * a p.2)]
  have hdiag : ∑ i : Fin m, a i * a i = ∑ i : Fin m, a i ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  have hlow : ∑ e ∈ upperPairs m, a e.2 * a e.1 = ∑ e ∈ upperPairs m, a e.1 * a e.2 :=
    Finset.sum_congr rfl fun e _ => mul_comm _ _
  rw [hdiag, hlow]; ring

/-- Almost-sure identity `knBlockEnergy h σ w = ∑ j, w j ^ 2 + knDelta h σ w`. -/
theorem knBlockEnergy_eq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B m : ℕ}
    {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    (fun ω => knBlockEnergy h σ w ω) =ᵐ[μ]
      fun ω => (∑ j : Fin m, w j ^ 2) + knDelta h σ w ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, (σ j ω : ℝ) ^ 2 = 1 := by
    rw [ae_all_iff]
    intro j
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  filter_upwards [hall] with ω hsq
  have hexp : knBlockEnergy h σ w ω =
      ∑ i : Fin m, ∑ j : Fin m,
        (if h i ω = h j ω then (σ i ω : ℝ) * (σ j ω : ℝ) * (w i * w j) else 0) := by
    simp only [knBlockEnergy, knBlockCoordR]
    calc ∑ r : Fin B, (∑ j : Fin m, if h j ω = r then (σ j ω : ℝ) * w j else 0) ^ 2
        = ∑ r : Fin B, ∑ i : Fin m, ∑ j : Fin m,
            (if h i ω = r then (σ i ω : ℝ) * w i else 0) *
            (if h j ω = r then (σ j ω : ℝ) * w j else 0) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin m, ∑ j : Fin m, ∑ r : Fin B,
            (if h i ω = r then (σ i ω : ℝ) * w i else 0) *
            (if h j ω = r then (σ j ω : ℝ) * w j else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i : Fin m, ∑ j : Fin m,
            if h i ω = h j ω then (σ i ω : ℝ) * (σ j ω : ℝ) * (w i * w j) else 0 := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_eq_single (h i ω)]
          · by_cases hij : h i ω = h j ω
            · rw [if_pos rfl, if_pos hij.symm, if_pos hij]; ring
            · rw [if_pos rfl, if_neg (Ne.symm hij), if_neg hij, mul_zero]
          · intro r _ hne; rw [if_neg hne.symm, zero_mul]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
  rw [hexp]
  let f : Fin m × Fin m → ℝ := fun p =>
    if h p.1 ω = h p.2 ω then (σ p.1 ω : ℝ) * (σ p.2 ω : ℝ) * (w p.1 * w p.2) else 0
  change ∑ i : Fin m, ∑ j : Fin m, f (i, j) = (∑ j : Fin m, w j ^ 2) + knDelta h σ w ω
  rw [sum_double_split f]
  have hdiag : ∑ i : Fin m, f (i, i) = ∑ i : Fin m, w i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f, if_pos rfl]
    calc (σ i ω : ℝ) * (σ i ω : ℝ) * (w i * w i) = (σ i ω : ℝ) ^ 2 * w i ^ 2 := by ring
      _ = w i ^ 2 := by rw [hsq i, one_mul]
  have hsym : ∑ e ∈ upperPairs m, f (e.2, e.1) = ∑ e ∈ upperPairs m, f e := by
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [f]
    by_cases hij : h e.1 ω = h e.2 ω
    · rw [if_pos hij, if_pos hij.symm]; ring
    · rw [if_neg hij, if_neg (Ne.symm hij)]
  have hkn : knDelta h σ w ω = 2 * ∑ e ∈ upperPairs m, f e := by
    simp only [knDelta]; congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [f, hashInd, signPair]; split_ifs <;> ring
  rw [hdiag, hsym, hkn]; ring

/-! ### 2. Sign-product and hash-collision expectations -/

/-- Exact expectation of a monomial `∏ j, σ j ^ (e j)` of independent Rademacher signs:
`1` if every exponent `e j` is even, `0` otherwise. -/
theorem IsKNBlock.integral_sign_prod_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (e : Fin m → ℕ) :
    ∫ ω, (∏ j : Fin m, (σ j ω : ℝ) ^ (e j)) ∂μ = if ∀ j : Fin m, Even (e j) then 1 else 0 := by
  have hind : iIndepFun (fun j : Fin m => fun ω => (σ j ω : ℝ) ^ (e j)) μ :=
    hB.sign_indep.comp (fun j (z : ℤ) => (z : ℝ) ^ (e j)) (fun _ => Measurable.of_discrete)
  have hmeas : ∀ j : Fin m, AEStronglyMeasurable (fun ω => (σ j ω : ℝ) ^ (e j)) μ := fun j =>
    ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ) ^ (e j))).comp
      (hB.sign_rad j).measurable).aestronglyMeasurable
  rw [hind.integral_fun_prod_eq_prod_integral hmeas]
  have hsingle : ∀ j : Fin m, ∫ ω, (σ j ω : ℝ) ^ (e j) ∂μ = if Even (e j) then 1 else 0 := by
    intro j
    by_cases hev : Even (e j)
    · rw [if_pos hev]
      have hae : (fun ω => (σ j ω : ℝ) ^ (e j)) =ᵐ[μ] fun _ => (1 : ℝ) := by
        filter_upwards [(hB.sign_rad j).mem] with ω hω
        rcases hω with h1 | h1 <;> rw [h1]
        · push_cast; exact hev.neg_one_pow
        · push_cast; exact one_pow _
      rw [integral_congr_ae hae, integral_const]
      simp only [probReal_univ, smul_eq_mul, one_mul]
    · rw [if_neg hev]
      have hodd : Odd (e j) := Nat.not_even_iff_odd.mp hev
      have hae : (fun ω => (σ j ω : ℝ) ^ (e j)) =ᵐ[μ] fun ω => (σ j ω : ℝ) := by
        filter_upwards [(hB.sign_rad j).mem] with ω hω
        rcases hω with h1 | h1 <;> rw [h1]
        · push_cast; exact hodd.neg_one_pow
        · push_cast; exact one_pow _
      rw [integral_congr_ae hae, (hB.sign_rad j).mean_zero]
  simp_rw [hsingle]
  by_cases hall : ∀ j : Fin m, Even (e j)
  · rw [if_pos hall]; exact Finset.prod_eq_one fun j _ => if_pos (hall j)
  · rw [if_neg hall]
    push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (if_neg hj₀)

/-- Incidence count of a single edge `e` at vertex `v` (avoids `Decidable` mismatch on `![...]`). -/
def pairDeg {m : ℕ} (e : Fin m × Fin m) (v : Fin m) : ℕ :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- Vertex degree of `v : Fin m` in a `k`-tuple of edges `E : Fin k → Fin m × Fin m`. -/
def edgeDeg {k m : ℕ} (E : Fin k → Fin m × Fin m) (v : Fin m) : ℕ :=
  ∑ t : Fin k, pairDeg (E t) v

private theorem edgeDeg_one {m : ℕ} (e : Fin m × Fin m) (v : Fin m) :
    edgeDeg (fun _ : Fin 1 => e) v = pairDeg e v := by
  simp [edgeDeg]

private theorem edgeDeg_two {m : ℕ} (e₁ e₂ : Fin m × Fin m) (v : Fin m) :
    edgeDeg ![e₁, e₂] v = pairDeg e₁ v + pairDeg e₂ v := by
  simp [edgeDeg, Fin.sum_univ_two]

private theorem edgeDeg_three {m : ℕ} (e₁ e₂ e₃ : Fin m × Fin m) (v : Fin m) :
    edgeDeg ![e₁, e₂, e₃] v = pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v := by
  simp [edgeDeg, Fin.sum_univ_three]

private theorem edgeDeg_four {m : ℕ} (e₁ e₂ e₃ e₄ : Fin m × Fin m) (v : Fin m) :
    edgeDeg ![e₁, e₂, e₃, e₄] v = pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v + pairDeg e₄ v := by
  simp [edgeDeg, Fin.sum_univ_four]

private theorem pairDeg_le_one {m : ℕ} {e : Fin m × Fin m} (he : e ∈ upperPairs m) (v : Fin m) :
    pairDeg e v ≤ 1 := by
  have hlt := mem_upperPairs.mp he
  simp only [pairDeg]; split_ifs <;> omega

private theorem pairDeg_eq_one_iff {m : ℕ} {e : Fin m × Fin m} (he : e ∈ upperPairs m) (v : Fin m) :
    pairDeg e v = 1 ↔ e.1 = v ∨ e.2 = v := by
  have hlt := mem_upperPairs.mp he
  simp only [pairDeg]; split_ifs <;> omega

private theorem pairDeg_eq_zero_iff {m : ℕ} {e : Fin m × Fin m} (v : Fin m) :
    pairDeg e v = 0 ↔ e.1 ≠ v ∧ e.2 ≠ v := by
  simp only [pairDeg]; split_ifs <;> simp_all

private theorem sum_pairDeg {m : ℕ} (e : Fin m × Fin m) :
    ∑ v : Fin m, pairDeg e v = 2 := by
  simp only [pairDeg, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Pointwise identity `∏ t, σ (E t).1 * σ (E t).2 = ∏ v, σ v ^ edgeDeg E v`. -/
theorem prod_signPair_eq_prod_pow {Ω : Type*} {k m : ℕ} (σ : Fin m → Ω → ℤ)
    (E : Fin k → Fin m × Fin m) (ω : Ω) :
    (∏ t : Fin k, signPair σ (E t) ω) = ∏ v : Fin m, (σ v ω : ℝ) ^ (edgeDeg E v) := by
  have hsingle : ∀ t : Fin k, signPair σ (E t) ω =
      ∏ v : Fin m, (σ v ω : ℝ) ^ (pairDeg (E t) v) := by
    intro t
    simp only [signPair, pairDeg, pow_add, Finset.prod_mul_distrib]
    have h1 : (∏ v : Fin m, (σ v ω : ℝ) ^ (if (E t).1 = v then 1 else 0)) = (σ (E t).1 ω : ℝ) := by
      rw [Finset.prod_eq_single (E t).1]; · simp
      · intro v _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∏ v : Fin m, (σ v ω : ℝ) ^ (if (E t).2 = v then 1 else 0)) = (σ (E t).2 ω : ℝ) := by
      rw [Finset.prod_eq_single (E t).2]; · simp
      · intro v _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
  simp_rw [hsingle]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [edgeDeg, Finset.prod_pow_eq_pow_sum]

/-- Pointwise weight-product identity `∏ t, w (E t).1 * w (E t).2 = ∏ v, w v ^ edgeDeg E v`. -/
private theorem prod_weight_eq_prod_pow {k m : ℕ} (w : Fin m → ℝ) (E : Fin k → Fin m × Fin m) :
    (∏ t : Fin k, w (E t).1 * w (E t).2) = ∏ v : Fin m, w v ^ (edgeDeg E v) := by
  have hsingle : ∀ t : Fin k, w (E t).1 * w (E t).2 = ∏ v : Fin m, w v ^ (pairDeg (E t) v) := by
    intro t
    simp only [pairDeg, pow_add, Finset.prod_mul_distrib]
    have h1 : (∏ v : Fin m, w v ^ (if (E t).1 = v then 1 else 0)) = w (E t).1 := by
      rw [Finset.prod_eq_single (E t).1]; · simp
      · intro v _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h2 : (∏ v : Fin m, w v ^ (if (E t).2 = v then 1 else 0)) = w (E t).2 := by
      rw [Finset.prod_eq_single (E t).2]; · simp
      · intro v _ hne; simp [hne.symm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1, h2]
  simp_rw [hsingle]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [edgeDeg, Finset.prod_pow_eq_pow_sum]

/-- Expectation of any `k`-fold product of `signPair`s is `1` iff every vertex has even degree. -/
theorem IsKNBlock.integral_prod_signPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m k : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (E : Fin k → Fin m × Fin m) :
    ∫ ω, (∏ t : Fin k, signPair σ (E t) ω) ∂μ = if ∀ v : Fin m, Even (edgeDeg E v) then 1 else 0 := by
  simp_rw [prod_signPair_eq_prod_pow]
  exact hB.integral_sign_prod_pow (edgeDeg E)

/-- Factoring hash-part and sign-part expectations via `hB.hash_sign_indep`. -/
theorem IsKNBlock.integral_prod_hash_mul_sign {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m k : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (E : Fin k → Fin m × Fin m) :
    ∫ ω, (∏ t : Fin k, hashInd h (E t) ω * signPair σ (E t) ω) ∂μ =
      (∫ ω, (∏ t : Fin k, hashInd h (E t) ω) ∂μ) *
        (if ∀ v : Fin m, Even (edgeDeg E v) then 1 else 0) := by
  have hsplit : (fun ω => ∏ t : Fin k, hashInd h (E t) ω * signPair σ (E t) ω) =
      fun ω => (∏ t : Fin k, hashInd h (E t) ω) * (∏ t : Fin k, signPair σ (E t) ω) := by
    funext ω; exact Finset.prod_mul_distrib
  rw [hsplit]
  let fH : (Fin m → Fin B) → ℝ := fun g => ∏ t : Fin k, if g (E t).1 = g (E t).2 then (1 : ℝ) else 0
  let fS : (Fin m → ℤ) → ℝ := fun s => ∏ t : Fin k, (s (E t).1 : ℝ) * (s (E t).2 : ℝ)
  have hfH : Measurable fH := Measurable.of_discrete
  have hfS : Measurable fS := Measurable.of_discrete
  have hind : IndepFun (fH ∘ fun ω j => h j ω) (fS ∘ fun ω j => σ j ω) μ :=
    hB.hash_sign_indep.comp hfH hfS
  have hmH : AEStronglyMeasurable (fH ∘ fun ω j => h j ω) μ :=
    (hfH.comp (measurable_pi_lambda _ fun j => (hB.hash_unif j).measurable)).aestronglyMeasurable
  have hmS : AEStronglyMeasurable (fS ∘ fun ω j => σ j ω) μ :=
    (hfS.comp (measurable_pi_lambda _ fun j => (hB.sign_rad j).measurable)).aestronglyMeasurable
  have hmul := hind.integral_fun_mul_eq_mul_integral hmH hmS
  change ∫ ω, (fH ∘ fun ω j => h j ω) ω * (fS ∘ fun ω j => σ j ω) ω ∂μ = _
  rw [hmul, ← hB.integral_prod_signPair E]
  rfl

/-- Probability that all indices in a nonempty finset `S` hash to the same bucket is `(1/B)^(|S|-1)`. -/
theorem IsKNBlock.prob_hash_all_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) {S : Finset (Fin m)} (hS : S.Nonempty) :
    μ.real {ω | ∃ r : Fin B, ∀ j ∈ S, h j ω = r} = (1 / (B : ℝ)) ^ (S.card - 1) := by
  have hunion : {ω | ∃ r : Fin B, ∀ j ∈ S, h j ω = r} =
      ⋃ r : Fin B, ⋂ j ∈ S, h j ⁻¹' {r} := by
    ext ω; simp
  rw [hunion]
  have hmeas_piece : ∀ r : Fin B, MeasurableSet (⋂ j ∈ S, h j ⁻¹' {r}) := fun r =>
    MeasurableSet.biInter S.countable_toSet fun j _ =>
      (hB.hash_unif j).measurable (MeasurableSet.singleton r)
  have hdisj : Pairwise fun r₁ r₂ : Fin B =>
      Disjoint (⋂ j ∈ S, h j ⁻¹' {r₁}) (⋂ j ∈ S, h j ⁻¹' {r₂}) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    obtain ⟨j₀, hj₀⟩ := hS
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
    exact hne ((h1 j₀ hj₀).symm.trans (h2 j₀ hj₀))
  rw [measureReal_iUnion_fintype hdisj hmeas_piece]
  have hpiece : ∀ r : Fin B, μ.real (⋂ j ∈ S, h j ⁻¹' {r}) = (1 / (B : ℝ)) ^ S.card := by
    intro r
    rw [measureReal_def,
      hB.hash_indep.measure_inter_preimage_eq_mul S (sets := fun _ => {r})
        (fun _ _ => MeasurableSet.singleton r),
      ENNReal.toReal_prod]
    calc ∏ j ∈ S, (μ (h j ⁻¹' {r})).toReal
        = ∏ _j ∈ S, (1 / (B : ℝ)) := by
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [← measureReal_def]
          exact (hB.hash_unif j).prob_eq r
      _ = (1 / (B : ℝ)) ^ S.card := by rw [Finset.prod_const]
  simp_rw [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
  have hcard : S.card = (S.card - 1) + 1 := (Nat.sub_add_cancel hS.card_pos).symm
  conv_lhs => rw [hcard, pow_succ]
  field_simp [hBne]

/-- Expectation of an indicator `{ω | P ω}` equals `μ.real {ω | P ω}`. -/
private theorem integral_ite_one_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Ω → Prop} [DecidablePred P] (hP : MeasurableSet {ω | P ω}) :
    ∫ ω, (if P ω then (1 : ℝ) else 0) ∂μ = μ.real {ω | P ω} := by
  have heq : (fun ω => if P ω then (1 : ℝ) else 0) =
      Set.indicator {ω | P ω} (fun _ => (1 : ℝ)) := by
    funext ω; simp [Set.indicator]
  rw [heq, integral_indicator hP, integral_const, smul_eq_mul, mul_one]
  simp only [measureReal_def, Measure.restrict_apply_univ]

/-- Single-edge hash collision expectation: `E[𝟙{h i = h j}] = 1 / B` for `i ≠ j`. -/
theorem IsKNBlock.integral_hashInd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) {i j : Fin m} (hij : i ≠ j) :
    ∫ ω, hashInd h (i, j) ω ∂μ = 1 / (B : ℝ) := by
  have hset : {ω | h i ω = h j ω} =
      {ω | ∃ r : Fin B, ∀ x ∈ ({i, j} : Finset (Fin m)), h x ω = r} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hEq => ⟨h i ω, fun x hx => by rcases hx with rfl | rfl; exact rfl; exact hEq.symm⟩,
      fun ⟨r, hr⟩ => (hr i (Or.inl rfl)).trans (hr j (Or.inr rfl)).symm⟩
  have hmeas : MeasurableSet {ω | h i ω = h j ω} :=
    measurableSet_eq_fun (hB.hash_unif i).measurable (hB.hash_unif j).measurable
  have hcard : ({i, j} : Finset (Fin m)).card = 2 := Finset.card_pair hij
  simp only [hashInd]
  rw [integral_ite_one_zero hmeas, hset, hB.prob_hash_all_eq hBpos (Finset.insert_nonempty i {j}),
    hcard]
  norm_num

/-- **Key two-edge hash collision lemma:** for ANY two distinct unordered edges `e ≠ f` in
`upperPairs m` (whether they share a vertex OR are vertex-disjoint!),
`E[𝟙{h e.1 = h e.2} · 𝟙{h f.1 = h f.2}] = 1 / B²`! -/
theorem IsKNBlock.integral_hashInd_mul_of_ne {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) {e f : Fin m × Fin m}
    (he : e ∈ upperPairs m) (hf : f ∈ upperPairs m) (hne : e ≠ f) :
    ∫ ω, hashInd h e ω * hashInd h f ω ∂μ = 1 / (B : ℝ) ^ 2 := by
  rw [mem_upperPairs] at he hf
  let Se : Finset (Fin m) := {e.1, e.2}
  let Sf : Finset (Fin m) := {f.1, f.2}
  by_cases hdisj : Disjoint Se Sf
  · have hind_sets := hB.hash_indep.indepFun_finset Se Sf hdisj
      (fun j => (hB.hash_unif j).measurable)
    let gE : (Se → Fin B) → ℝ := fun u =>
      if u ⟨e.1, Finset.mem_insert_self _ _⟩ =
         u ⟨e.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ then 1 else 0
    let gF : (Sf → Fin B) → ℝ := fun u =>
      if u ⟨f.1, Finset.mem_insert_self _ _⟩ =
         u ⟨f.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ then 1 else 0
    have hind : IndepFun (gE ∘ fun ω (x : Se) => h x.1 ω)
        (gF ∘ fun ω (x : Sf) => h x.1 ω) μ :=
      hind_sets.comp Measurable.of_discrete Measurable.of_discrete
    have hmE : AEStronglyMeasurable (gE ∘ fun ω (x : Se) => h x.1 ω) μ :=
      (Measurable.of_discrete.comp (measurable_pi_lambda _ fun (x : Se) =>
        (hB.hash_unif x.1).measurable)).aestronglyMeasurable
    have hmF : AEStronglyMeasurable (gF ∘ fun ω (x : Sf) => h x.1 ω) μ :=
      (Measurable.of_discrete.comp (measurable_pi_lambda _ fun (x : Sf) =>
        (hB.hash_unif x.1).measurable)).aestronglyMeasurable
    have hmul := hind.integral_fun_mul_eq_mul_integral hmE hmF
    have heqE : (gE ∘ fun ω (x : Se) => h x.1 ω) = fun ω => hashInd h e ω := rfl
    have heqF : (gF ∘ fun ω (x : Sf) => h x.1 ω) = fun ω => hashInd h f ω := rfl
    rw [heqE, heqF] at hmul
    rw [hmul, hB.integral_hashInd hBpos he.ne, hB.integral_hashInd hBpos hf.ne]
    ring
  · rw [Finset.not_disjoint_iff] at hdisj
    obtain ⟨v, hvE, hvF⟩ := hdisj
    have hS_eq : {ω | h e.1 ω = h e.2 ω ∧ h f.1 ω = h f.2 ω} =
        {ω | ∃ r : Fin B, ∀ x ∈ Se ∪ Sf, h x ω = r} := by
      ext ω
      simp only [Set.mem_setOf_eq, Finset.mem_union, Se, Sf, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h v ω, fun x hx => ?_⟩
        simp only [Se, Sf, Finset.mem_insert, Finset.mem_singleton] at hvE hvF
        rcases hvE with rfl | rfl <;> rcases hvF with hfv | hfv <;>
          rcases hx with (rfl | rfl) | (rfl | rfl) <;> simp_all
      · rintro ⟨r, hr⟩
        exact ⟨(hr e.1 (Or.inl (Or.inl rfl))).trans (hr e.2 (Or.inl (Or.inr rfl))).symm,
          (hr f.1 (Or.inr (Or.inl rfl))).trans (hr f.2 (Or.inr (Or.inr rfl))).symm⟩
    have hcard_inter : (Se ∩ Sf).card = 1 := by
      have hpos : 1 ≤ (Se ∩ Sf).card := Finset.one_le_card.mpr ⟨v, Finset.mem_inter.mpr ⟨hvE, hvF⟩⟩
      have hle2 : (Se ∩ Sf).card ≤ 2 := by
        calc (Se ∩ Sf).card ≤ Se.card := Finset.card_le_card Finset.inter_subset_left
          _ = 2 := Finset.card_pair he.ne
      have hne2 : (Se ∩ Sf).card ≠ 2 := by
        intro h2
        have hSe2 : Se.card = 2 := Finset.card_pair he.ne
        have hSf2 : Sf.card = 2 := Finset.card_pair hf.ne
        have hSub1 : Se ∩ Sf = Se := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hSub2 : Se ∩ Sf = Sf := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        have hEq : Se = Sf := hSub1.symm.trans hSub2
        have h1 : e.1 ∈ Sf := hEq ▸ Finset.mem_insert_self _ _
        have h2' : e.2 ∈ Sf := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Sf, Finset.mem_insert, Finset.mem_singleton] at h1 h2'
        apply hne
        ext <;> rcases h1 with h1 | h1 <;> rcases h2' with h2' | h2' <;> omega
      omega
    have hcard_union : (Se ∪ Sf).card = 3 := by
      have hu := Finset.card_union_add_card_inter Se Sf
      have hSe2 : Se.card = 2 := Finset.card_pair he.ne
      have hSf2 : Sf.card = 2 := Finset.card_pair hf.ne
      omega
    have hprod_eq : (fun ω => hashInd h e ω * hashInd h f ω) =
        fun ω => if h e.1 ω = h e.2 ω ∧ h f.1 ω = h f.2 ω then (1 : ℝ) else 0 := by
      funext ω; simp only [hashInd]; split_ifs <;> simp_all
    have hmeas : MeasurableSet {ω | h e.1 ω = h e.2 ω ∧ h f.1 ω = h f.2 ω} :=
      (measurableSet_eq_fun (hB.hash_unif e.1).measurable (hB.hash_unif e.2).measurable).inter
        (measurableSet_eq_fun (hB.hash_unif f.1).measurable (hB.hash_unif f.2).measurable)
    rw [hprod_eq, integral_ite_one_zero hmeas, hS_eq,
      hB.prob_hash_all_eq hBpos ⟨v, Finset.mem_union_left _ hvE⟩, hcard_union]
    norm_num

/-! ### 3. Integrability of bounded polynomial terms -/

private theorem integrable_pairTerm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m k : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (E : Fin k → Fin m × Fin m) (c : ℝ) :
    Integrable (fun ω => c * ∏ t : Fin k, hashInd h (E t) ω * signPair σ (E t) ω) μ := by
  have hm : Measurable (fun ω => c * ∏ t : Fin k, hashInd h (E t) ω * signPair σ (E t) ω) := by
    refine measurable_const.mul (Finset.measurable_prod Finset.univ fun t _ => ?_)
    have mh : Measurable (hashInd h (E t)) :=
      (Measurable.of_discrete (f := fun p : Fin B × Fin B => if p.1 = p.2 then (1 : ℝ) else 0)).comp
        ((hB.hash_unif (E t).1).measurable.prodMk (hB.hash_unif (E t).2).measurable)
    have ms : Measurable (signPair σ (E t)) :=
      (Measurable.of_discrete.comp (hB.sign_rad (E t).1).measurable).mul
        (Measurable.of_discrete.comp (hB.sign_rad (E t).2).measurable)
    exact mh.mul ms
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ j ω : ℝ)| = 1 := by
    rw [ae_all_iff]
    intro j
    filter_upwards [(hB.sign_rad j).mem] with ω hω
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  refine Integrable.mono' (integrable_const |c|) hm.aestronglyMeasurable ?_
  filter_upwards [hall] with ω hω
  rw [Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  have hprod_le : (∏ t : Fin k, |hashInd h (E t) ω * signPair σ (E t) ω|) ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun t _ => ?_
    rw [abs_mul]
    have hh : |hashInd h (E t) ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
    have hs : |signPair σ (E t) ω| = 1 := by
      simp only [signPair, abs_mul, hω (E t).1, hω (E t).2, mul_one]
    rw [hs, mul_one]; exact hh
  exact mul_le_of_le_one_right (abs_nonneg c) hprod_le

/-! ### 4. First moment: `E[Δ] = 0` and `E[Y] = ∑ w j ^ 2` -/

/-- First central moment: `E[Δ] = 0`. -/
theorem IsKNBlock.knDelta_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    ∫ ω, knDelta h σ w ω ∂μ = 0 := by
  simp only [knDelta]
  rw [integral_const_mul, integral_finsetSum _ fun e _ => ?_]
  · have hzero : ∀ e ∈ upperPairs m,
        ∫ ω, hashInd h e ω * signPair σ e ω * (w e.1 * w e.2) ∂μ = 0 := by
      intro e he
      rw [mem_upperPairs] at he
      rw [integral_mul_const]
      have h1 : (fun ω => hashInd h e ω * signPair σ e ω) =
          fun ω => ∏ t : Fin 1, hashInd h ((fun _ : Fin 1 => e) t) ω *
            signPair σ ((fun _ : Fin 1 => e) t) ω := by
        funext ω; simp
      rw [h1, hB.integral_prod_hash_mul_sign]
      have hnot : ¬ ∀ v : Fin m, Even (edgeDeg (fun _ : Fin 1 => e) v) := by
        intro hall
        have hd := hall e.1
        rw [edgeDeg_one] at hd
        simp only [pairDeg, if_neg he.ne'] at hd
        simp only [↓reduceIte] at hd
        norm_num at hd
      rw [if_neg hnot, mul_zero, zero_mul]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · have := integrable_pairTerm hB (fun _ : Fin 1 => e) (w e.1 * w e.2)
    simpa [mul_comm] using this

/-- Unbiasedness of a Kane–Nelson block: `E[Y] = ∑ j, w j ^ 2`. -/
theorem IsKNBlock.knBlockEnergy_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    ∫ ω, knBlockEnergy h σ w ω ∂μ = ∑ j : Fin m, w j ^ 2 := by
  rw [integral_congr_ae (knBlockEnergy_eq_ae hB w)]
  have hint_delta : Integrable (knDelta h σ w) μ := by
    refine Integrable.const_mul (integrable_finsetSum _ fun e _ => ?_) 2
    have := integrable_pairTerm hB (fun _ : Fin 1 => e) (w e.1 * w e.2)
    simpa [mul_comm] using this
  rw [integral_add (integrable_const _) hint_delta, integral_const, hB.knDelta_integral w]
  simp only [probReal_univ, smul_eq_mul, one_mul, add_zero]

/-! ### 5. Second central moment: `E[Δ²] = (2 / B) · ((∑ w²)² - ∑ w⁴)` -/

/-- Two edges in `upperPairs m` have all even vertex degrees iff they are equal. -/
private theorem even_edgeDeg_two_iff {m : ℕ} {e₁ e₂ : Fin m × Fin m}
    (he₁ : e₁ ∈ upperPairs m) (he₂ : e₂ ∈ upperPairs m) :
    (∀ v : Fin m, Even (edgeDeg ![e₁, e₂] v)) ↔ e₁ = e₂ := by
  have hlt1 := mem_upperPairs.mp he₁
  have hlt2 := mem_upperPairs.mp he₂
  constructor
  · intro hall
    have h1 := hall e₁.1; rw [edgeDeg_two] at h1
    have h2 := hall e₁.2; rw [edgeDeg_two] at h2
    have hp11 : pairDeg e₁ e₁.1 = 1 := (pairDeg_eq_one_iff he₁ e₁.1).mpr (Or.inl rfl)
    have hp12 : pairDeg e₁ e₁.2 = 1 := (pairDeg_eq_one_iff he₁ e₁.2).mpr (Or.inr rfl)
    rw [hp11] at h1; rw [hp12] at h2
    have hle1 : pairDeg e₂ e₁.1 ≤ 1 := pairDeg_le_one he₂ e₁.1
    have hle2 : pairDeg e₂ e₁.2 ≤ 1 := pairDeg_le_one he₂ e₁.2
    obtain ⟨k1, hk1⟩ := h1; obtain ⟨k2, hk2⟩ := h2
    have heq1 : pairDeg e₂ e₁.1 = 1 := by omega
    have heq2 : pairDeg e₂ e₁.2 = 1 := by omega
    rw [pairDeg_eq_one_iff he₂] at heq1 heq2
    ext <;> rcases heq1 with ha | ha <;> rcases heq2 with hb | hb <;> omega
  · rintro rfl v
    rw [edgeDeg_two]
    exact ⟨pairDeg e₁ v, by omega⟩

/-- **Exact 2nd central moment (variance) of a Kane–Nelson block:**
`E[Δ²] = (2 / B) · ((∑ w j ^ 2)² - ∑ w j ^ 4)`. -/
theorem IsKNBlock.knDelta_sq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    ∫ ω, (knDelta h σ w ω) ^ 2 ∂μ =
      (2 / (B : ℝ)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by
  have hexp : (fun ω => (knDelta h σ w ω) ^ 2) = fun ω =>
      4 * ∑ p ∈ upperPairs m ×ˢ upperPairs m,
        (w p.1.1 * w p.1.2 * (w p.2.1 * w p.2.2)) *
          (∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω * signPair σ (![p.1, p.2] t) ω) := by
    funext ω
    simp only [knDelta, mul_pow]
    congr 1
    · norm_num
    · rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
  rw [hexp, integral_const_mul,
    integral_finsetSum _ fun p _ => integrable_pairTerm hB ![p.1, p.2] _]
  have hterm : ∀ p ∈ upperPairs m ×ˢ upperPairs m,
      ∫ ω, (w p.1.1 * w p.1.2 * (w p.2.1 * w p.2.2)) *
        (∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω * signPair σ (![p.1, p.2] t) ω) ∂μ =
      if p.1 = p.2 then (1 / (B : ℝ)) * (w p.1.1 ^ 2 * w p.1.2 ^ 2) else 0 := by
    intro p hp
    rw [Finset.mem_product] at hp
    rw [integral_const_mul, hB.integral_prod_hash_mul_sign]
    by_cases heq : p.1 = p.2
    · have hall : ∀ v : Fin m, Even (edgeDeg ![p.1, p.2] v) :=
        (even_edgeDeg_two_iff hp.1 hp.2).mpr heq
      rw [if_pos hall, if_pos heq, mul_one]
      have hsq : (fun ω => ∏ t : Fin 2, hashInd h (![p.1, p.2] t) ω) =
          fun ω => hashInd h p.1 ω := by
        funext ω
        simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ← heq, hashInd]
        split_ifs <;> norm_num
      rw [hsq, hB.integral_hashInd hBpos (mem_upperPairs.mp hp.1).ne, ← heq]; ring
    · have hnot : ¬ ∀ v : Fin m, Even (edgeDeg ![p.1, p.2] v) := by
        rwa [even_edgeDeg_two_iff hp.1 hp.2]
      rw [if_neg hnot, if_neg heq, mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  have hinner : ∀ e₁ ∈ upperPairs m,
      (∑ e₂ ∈ upperPairs m, if e₁ = e₂ then (1 / (B : ℝ)) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) else 0) =
      (1 / (B : ℝ)) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) := fun e₁ he₁ => by
    rw [Finset.sum_ite_eq, if_pos he₁]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  have h2 := two_mul_sum_upperPairs (fun j => w j ^ 2)
  have hpow4 : (∑ j : Fin m, (w j ^ 2) ^ 2) = ∑ j : Fin m, w j ^ 4 :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [hpow4] at h2
  calc 4 * (1 / (B : ℝ) * ∑ e ∈ upperPairs m, w e.1 ^ 2 * w e.2 ^ 2)
      = (2 / (B : ℝ)) * (2 * ∑ e ∈ upperPairs m, w e.1 ^ 2 * w e.2 ^ 2) := by ring
    _ = (2 / (B : ℝ)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by rw [h2]

/-! ### 6. Third central moment: `[0, (8/B²) · S₂ · (S₂² - S₄)]` -/

/-- Three edges in `upperPairs m` with all even vertex degrees are pairwise distinct and share
their vertices in a triangle `{e₁.1, e₁.2, c}`. -/
private theorem even_edgeDeg_three_props {m : ℕ} {e₁ e₂ e₃ : Fin m × Fin m}
    (he₁ : e₁ ∈ upperPairs m) (he₂ : e₂ ∈ upperPairs m) (he₃ : e₃ ∈ upperPairs m)
    (hall : ∀ v : Fin m, Even (edgeDeg ![e₁, e₂, e₃] v)) :
    e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
    (∃ c : Fin m, c ≠ e₁.1 ∧ c ≠ e₁.2 ∧
      ({e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin m)) = {e₁.1, e₁.2, c} ∧
      ∀ v : Fin m, edgeDeg ![e₁, e₂, e₃] v = if v ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) then 2 else 0) := by
  have he1lt := mem_upperPairs.mp he₁
  have he2lt := mem_upperPairs.mp he₂
  have hno_eq : ∀ a b c : Fin m × Fin m, c ∈ upperPairs m →
      (∀ v, Even (pairDeg a v + pairDeg b v + pairDeg c v)) → a ≠ b := by
    intro a b c hc hE hab
    subst hab
    obtain ⟨k, hk⟩ := hE c.1
    have hc1 : pairDeg c c.1 = 1 := (pairDeg_eq_one_iff hc c.1).mpr (Or.inl rfl)
    omega
  have hE : ∀ v, Even (pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v) := fun v => by
    simpa [edgeDeg_three] using hall v
  have h12 : e₁ ≠ e₂ := hno_eq e₁ e₂ e₃ he₃ hE
  have h13 : e₁ ≠ e₃ := hno_eq e₁ e₃ e₂ he₂ fun v => by
    obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩
  have h23 : e₂ ≠ e₃ := hno_eq e₂ e₃ e₁ he₁ fun v => by
    obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩
  refine ⟨h12, h13, h23, ?_⟩
  have hdeg_02 : ∀ v : Fin m, edgeDeg ![e₁, e₂, e₃] v = 0 ∨ edgeDeg ![e₁, e₂, e₃] v = 2 := by
    intro v
    obtain ⟨k, hk⟩ := hE v
    have h1 := pairDeg_le_one he₁ v
    have h2 := pairDeg_le_one he₂ v
    have h3 := pairDeg_le_one he₃ v
    rw [edgeDeg_three]; omega
  -- Since `e₂ ≠ e₁`, `e₂` has an endpoint `c ∉ {e₁.1, e₁.2}`.
  have hex_c : ∃ c : Fin m, (c = e₂.1 ∨ c = e₂.2) ∧ c ≠ e₁.1 ∧ c ≠ e₁.2 := by
    by_cases h1 : e₂.1 ≠ e₁.1 ∧ e₂.1 ≠ e₁.2
    · exact ⟨e₂.1, Or.inl rfl, h1.1, h1.2⟩
    · by_cases h2 : e₂.2 ≠ e₁.1 ∧ e₂.2 ≠ e₁.2
      · exact ⟨e₂.2, Or.inr rfl, h2.1, h2.2⟩
      · exfalso; apply h12
        push Not at h1 h2
        by_cases ha : e₂.1 = e₁.1 <;> by_cases hb : e₂.2 = e₁.1
        · omega
        · have hb' := h2 hb; ext <;> omega
        · have ha' := h1 ha; ext <;> omega
        · have ha' := h1 ha; have hb' := h2 hb; omega
  obtain ⟨c, hc2, hc11, hc12⟩ := hex_c
  have hdeg_pos : ∀ v ∈ ({e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin m)),
      edgeDeg ![e₁, e₂, e₃] v = 2 := by
    intro v hv
    rcases hdeg_02 v with h0 | h2
    · exfalso
      rw [edgeDeg_three] at h0
      have z1 : pairDeg e₁ v = 0 := by omega
      have z2 : pairDeg e₂ v = 0 := by omega
      have z3 : pairDeg e₃ v = 0 := by omega
      rw [pairDeg_eq_zero_iff] at z1 z2 z3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
    · exact h2
  have hsum_deg : ∑ v : Fin m, edgeDeg ![e₁, e₂, e₃] v = 6 := by
    simp_rw [edgeDeg_three, Finset.sum_add_distrib, sum_pairDeg]
  let S : Finset (Fin m) := {e₁.1, e₁.2, c}
  have hS3 : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [he1lt.ne, hc11.symm]),
      Finset.card_pair hc12.symm]
  have hS_sub : S ⊆ ({e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2} : Finset (Fin m)) := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
    rcases hv with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · rcases hc2 with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hS_deg : ∀ v ∈ S, edgeDeg ![e₁, e₂, e₃] v = 2 := fun v hv => hdeg_pos v (hS_sub hv)
  have houtside : ∀ v ∉ S, edgeDeg ![e₁, e₂, e₃] v = 0 := by
    have hsumS : ∑ v ∈ S, edgeDeg ![e₁, e₂, e₃] v = 6 := by
      rw [Finset.sum_congr rfl hS_deg, Finset.sum_const, hS3]; norm_num
    have hsum_compl : ∑ v ∈ Finset.univ \ S, edgeDeg ![e₁, e₂, e₃] v = 0 := by
      have htot := Finset.sum_sdiff (Finset.subset_univ S) (f := edgeDeg ![e₁, e₂, e₃])
      omega
    intro v hv
    exact Finset.sum_eq_zero_iff.mp hsum_compl v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩)
  refine ⟨c, hc11, hc12, ?_, fun v => by
    by_cases hv : v ∈ S
    · rw [if_pos hv]; exact hS_deg v hv
    · rw [if_neg hv]; exact houtside v hv⟩
  ext v
  exact ⟨fun hv => by by_contra hnot; have := hdeg_pos v hv; have := houtside v hnot; omega,
    fun hv => hS_sub hv⟩

/-- Cube expansion of `knDelta h σ w`. -/
private theorem knDelta_cube_eq {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℝ) (ω : Ω) :
    (knDelta h σ w ω) ^ 3 =
      8 * ∑ e₁ ∈ upperPairs m, ∑ e₂ ∈ upperPairs m, ∑ e₃ ∈ upperPairs m,
        (w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2)) *
          (∏ t : Fin 3, hashInd h (![e₁, e₂, e₃] t) ω * signPair σ (![e₁, e₂, e₃] t) ω) := by
  simp only [knDelta, mul_pow]
  congr 1
  · norm_num
  · rw [pow_three, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₃ _ => ?_
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- **3rd central moment lower bound:** `0 ≤ E[Δ³]`. -/
theorem IsKNBlock.knDelta_cube_integral_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    0 ≤ ∫ ω, (knDelta h σ w ω) ^ 3 ∂μ := by
  simp_rw [knDelta_cube_eq]
  rw [integral_const_mul]
  refine mul_nonneg (by norm_num) ?_
  rw [integral_finsetSum _ fun e₁ _ =>
    integrable_finsetSum _ fun e₂ _ =>
      integrable_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
  refine Finset.sum_nonneg fun e₁ he₁ => ?_
  rw [integral_finsetSum _ fun e₂ _ =>
    integrable_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
  refine Finset.sum_nonneg fun e₂ he₂ => ?_
  rw [integral_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
  refine Finset.sum_nonneg fun e₃ he₃ => ?_
  rw [integral_const_mul, hB.integral_prod_hash_mul_sign]
  by_cases hall : ∀ v : Fin m, Even (edgeDeg ![e₁, e₂, e₃] v)
  · rw [if_pos hall, mul_one]
    obtain ⟨_, _, _, c, _, _, _, hdeg⟩ := even_edgeDeg_three_props he₁ he₂ he₃ hall
    have hprod_w : w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2) =
        ∏ v : Fin m, w v ^ (edgeDeg ![e₁, e₂, e₃] v) := by
      rw [← prod_weight_eq_prod_pow w ![e₁, e₂, e₃]]
      simp [Fin.prod_univ_three, mul_assoc]
    have hw_nn : 0 ≤ w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2) := by
      rw [hprod_w]
      refine Finset.prod_nonneg fun v _ => ?_
      rw [hdeg v]; split_ifs <;> positivity
    have hh_nn : 0 ≤ ∫ ω, (∏ t : Fin 3, hashInd h (![e₁, e₂, e₃] t) ω) ∂μ := by
      refine integral_nonneg fun ω => Finset.prod_nonneg fun t _ => ?_
      simp only [hashInd]; split_ifs <;> norm_num
    exact mul_nonneg hw_nn hh_nn
  · rw [if_neg hall, mul_zero, mul_zero]

/-- Two edges in `upperPairs m` with the same vertex pair are equal. -/
private theorem upperPairs_eq_of_pair_eq {m : ℕ} {a b : Fin m × Fin m}
    (ha : a ∈ upperPairs m) (hb : b ∈ upperPairs m)
    (hs : ({a.1, a.2} : Finset (Fin m)) = {b.1, b.2}) : a = b := by
  have halt := mem_upperPairs.mp ha; have hblt := mem_upperPairs.mp hb
  have h1 : a.1 ∈ ({b.1, b.2} : Finset (Fin m)) := hs ▸ Finset.mem_insert_self _ _
  have h2 : a.2 ∈ ({b.1, b.2} : Finset (Fin m)) :=
    hs ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- **3rd central moment upper bound:**
`E[Δ³] ≤ (8 / B²) · (∑ w j ^ 2) · ((∑ w j ^ 2)² - ∑ w j ^ 4)`. -/
theorem IsKNBlock.knDelta_cube_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    ∫ ω, (knDelta h σ w ω) ^ 3 ∂μ ≤
      (8 / (B : ℝ) ^ 2) * (∑ j : Fin m, w j ^ 2) *
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by
  simp_rw [knDelta_cube_eq]
  rw [integral_const_mul,
    integral_finsetSum _ fun e₁ _ =>
      integrable_finsetSum _ fun e₂ _ =>
        integrable_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
  have hinner : ∀ e₁ ∈ upperPairs m,
      ∫ ω, (∑ e₂ ∈ upperPairs m, ∑ e₃ ∈ upperPairs m,
        (w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2)) *
          (∏ t : Fin 3, hashInd h (![e₁, e₂, e₃] t) ω * signPair σ (![e₁, e₂, e₃] t) ω)) ∂μ ≤
      (2 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) * (∑ c : Fin m, w c ^ 2) := by
    intro e₁ he₁
    rw [integral_finsetSum _ fun e₂ _ =>
      integrable_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
    have hstep1 : (∑ e₂ ∈ upperPairs m, ∫ ω, (∑ e₃ ∈ upperPairs m,
          (w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2)) *
            (∏ t : Fin 3, hashInd h (![e₁, e₂, e₃] t) ω * signPair σ (![e₁, e₂, e₃] t) ω)) ∂μ) =
        ∑ p ∈ upperPairs m ×ˢ upperPairs m,
          (w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2)) *
            (∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ) *
              (if ∀ v : Fin m, Even (edgeDeg ![e₁, p.1, p.2] v) then 1 else 0) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [integral_finsetSum _ fun e₃ _ => integrable_pairTerm hB ![e₁, e₂, e₃] _]
      refine Finset.sum_congr rfl fun e₃ _ => ?_
      rw [integral_const_mul, hB.integral_prod_hash_mul_sign]; ring
    rw [hstep1]
    let Good := (upperPairs m ×ˢ upperPairs m).filter fun p =>
      ∀ v : Fin m, Even (edgeDeg ![e₁, p.1, p.2] v)
    have hfilt : (∑ p ∈ upperPairs m ×ˢ upperPairs m,
          (w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2)) *
            (∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ) *
              (if ∀ v : Fin m, Even (edgeDeg ![e₁, p.1, p.2] v) then 1 else 0)) =
        ∑ p ∈ Good,
          (w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2)) *
            (∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      split_ifs <;> ring
    rw [hfilt]
    let key : (Fin m × Fin m) × (Fin m × Fin m) → Fin m × Bool := fun p =>
      (if p.1.1 = e₁.1 ∨ p.1.1 = e₁.2 then p.1.2 else p.1.1,
       decide (p.1.1 = e₁.1 ∨ p.1.2 = e₁.1))
    have hkey_c_lemma : ∀ p : (Fin m × Fin m) × (Fin m × Fin m),
        p.1 ∈ upperPairs m → e₁ ≠ p.1 →
        ∀ c : Fin m, p.1.1 ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) →
          p.1.2 ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) → (key p).1 = c := by
      intro p hp1 h12 c h1 h2
      have hp1_lt := mem_upperPairs.mp hp1
      have he1_lt := mem_upperPairs.mp he₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      simp only [key]
      split_ifs with ha
      · rcases h2 with h2 | h2 | h2
        · exfalso; apply h12; ext <;> rcases ha with ha | ha <;> omega
        · exfalso; apply h12; ext <;> rcases ha with ha | ha <;> omega
        · exact h2
      · push Not at ha
        rcases h1 with h1 | h1 | h1
        · exact (ha.1 h1).elim
        · exact (ha.2 h1).elim
        · exact h1
    have hle_key : ∀ p ∈ Good,
        (w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2)) *
          (∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ) ≤
        (1 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2 * w (key p).1 ^ 2) := by
      intro p hp
      simp only [Good, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hall⟩ := hp
      obtain ⟨h12, _, _, c, hc11, hc12, hverts, hdeg⟩ := even_edgeDeg_three_props he₁ hp1 hp2 hall
      have hp1_in : p.1.1 ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) ∧
          p.1.2 ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) := by rw [← hverts]; simp
      have hkey_c : (key p).1 = c := hkey_c_lemma p hp1 h12 c hp1_in.1 hp1_in.2
      have hw_eq : w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2) =
          w e₁.1 ^ 2 * w e₁.2 ^ 2 * w c ^ 2 := by
        have hprod : w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2) =
            ∏ v : Fin m, w v ^ (edgeDeg ![e₁, p.1, p.2] v) := by
          rw [← prod_weight_eq_prod_pow w ![e₁, p.1, p.2]]
          simp [Fin.prod_univ_three, mul_assoc]
        rw [hprod]
        have h1 : ∀ v : Fin m, w v ^ (edgeDeg ![e₁, p.1, p.2] v) =
            if v ∈ ({e₁.1, e₁.2, c} : Finset (Fin m)) then w v ^ 2 else 1 := fun v => by
          rw [hdeg v]; split_ifs <;> simp
        simp_rw [h1, Finset.prod_ite_mem, Finset.univ_inter]
        rw [Finset.prod_insert (by simp [hc11.symm, (mem_upperPairs.mp he₁).ne]),
          Finset.prod_pair hc12.symm]
        ring
      have hh_le : ∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ ≤ 1 / (B : ℝ) ^ 2 := by
        rw [← hB.integral_hashInd_mul_of_ne hBpos he₁ hp1 h12]
        have hint3 : Integrable (fun ω => ∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) μ := by
          refine Integrable.mono' (integrable_const 1) ?_ ?_
          · exact (Finset.measurable_prod Finset.univ fun t _ =>
              (Measurable.of_discrete (f := fun q : Fin B × Fin B =>
                if q.1 = q.2 then (1 : ℝ) else 0)).comp
                ((hB.hash_unif (![e₁, p.1, p.2] t).1).measurable.prodMk
                  (hB.hash_unif (![e₁, p.1, p.2] t).2).measurable)).aestronglyMeasurable
          · filter_upwards with ω
            rw [Real.norm_eq_abs, Finset.abs_prod]
            refine Finset.prod_le_one (fun _ _ => abs_nonneg _) fun t _ => ?_
            simp only [hashInd]; split_ifs <;> norm_num
        have hint2 : Integrable (fun ω => hashInd h e₁ ω * hashInd h p.1 ω) μ := by
          refine Integrable.mono' (integrable_const 1) ?_ ?_
          · exact (((Measurable.of_discrete (f := fun q : Fin B × Fin B =>
              if q.1 = q.2 then (1 : ℝ) else 0)).comp
              ((hB.hash_unif e₁.1).measurable.prodMk (hB.hash_unif e₁.2).measurable)).mul
              ((Measurable.of_discrete (f := fun q : Fin B × Fin B =>
                if q.1 = q.2 then (1 : ℝ) else 0)).comp
                ((hB.hash_unif p.1.1).measurable.prodMk
                  (hB.hash_unif p.1.2).measurable))).aestronglyMeasurable
          · filter_upwards with ω
            rw [Real.norm_eq_abs, abs_mul]
            have ha : |hashInd h e₁ ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
            have hb : |hashInd h p.1 ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
            nlinarith [abs_nonneg (hashInd h e₁ ω), abs_nonneg (hashInd h p.1 ω)]
        refine integral_mono hint3 hint2 fun ω => ?_
        simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          hashInd]
        split_ifs <;> norm_num
      rw [hkey_c, hw_eq]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (w e₁.1)) (sq_nonneg (w e₁.2))) (sq_nonneg (w c)),
        hh_le]
    have hinj : Set.InjOn key Good := by
      intro p hp q hq heq
      simp only [Finset.mem_coe, Good, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨⟨hp1, hp2⟩, hallp⟩ := hp
      obtain ⟨⟨hq1, hq2⟩, hallq⟩ := hq
      obtain ⟨hp12, hp13, hp23, cp, _, _, hvp, _⟩ := even_edgeDeg_three_props he₁ hp1 hp2 hallp
      obtain ⟨hq12, hq13, hq23, cq, _, _, hvq, _⟩ := even_edgeDeg_three_props he₁ hq1 hq2 hallq
      have hp1_in : p.1.1 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) ∧
          p.1.2 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) := by rw [← hvp]; simp
      have hq1_in : q.1.1 ∈ ({e₁.1, e₁.2, cq} : Finset (Fin m)) ∧
          q.1.2 ∈ ({e₁.1, e₁.2, cq} : Finset (Fin m)) := by rw [← hvq]; simp
      have hc_eq : cp = cq :=
        (hkey_c_lemma p hp1 hp12 cp hp1_in.1 hp1_in.2).symm.trans
          ((congrArg Prod.fst heq).trans (hkey_c_lemma q hq1 hq12 cq hq1_in.1 hq1_in.2))
      subst hc_eq
      have hsame_set : ∀ (e : Fin m × Fin m), e ∈ upperPairs m → e ≠ e₁ →
          e.1 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) →
          e.2 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) →
          ((e.1 = e₁.1 ∨ e.2 = e₁.1) → ({e.1, e.2} : Finset (Fin m)) = {e₁.1, cp}) ∧
          (¬(e.1 = e₁.1 ∨ e.2 = e₁.1) → ({e.1, e.2} : Finset (Fin m)) = {e₁.2, cp}) := by
        intro e he hne h1 h2
        have helt := mem_upperPairs.mp he; have he1lt := mem_upperPairs.mp he₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        constructor
        · intro hhas; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exfalso; omega
          · exfalso; exact hne (Prod.ext h1 h2)
          · rw [h1, h2]
          · exfalso; omega
          · exfalso; omega
          · exfalso; rcases hhas with ha | ha <;> omega
          · rw [h1, h2]; tauto
          · exfalso; rcases hhas with ha | ha <;> omega
          · exfalso; omega
        · intro hno; push Not at hno; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
          · exfalso; exact hno.1 h1
          · exfalso; exact hno.1 h1
          · exfalso; exact hno.1 h1
          · exfalso; exact hno.2 h2
          · exfalso; omega
          · rw [h1, h2]
          · exfalso; exact hno.2 h2
          · rw [h1, h2]; tauto
          · exfalso; omega
      have hbool : (p.1.1 = e₁.1 ∨ p.1.2 = e₁.1) ↔ (q.1.1 = e₁.1 ∨ q.1.2 = e₁.1) := by
        have hb := congrArg Prod.snd heq; simp only [key, decide_eq_decide] at hb; exact hb
      have hp2_in : p.2.1 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) ∧
          p.2.2 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) := by rw [← hvp]; simp
      have hq2_in : q.2.1 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) ∧
          q.2.2 ∈ ({e₁.1, e₁.2, cp} : Finset (Fin m)) := by rw [← hvq]; simp
      have heq1 : p.1 = q.1 := by
        apply upperPairs_eq_of_pair_eq hp1 hq1
        by_cases hhas : p.1.1 = e₁.1 ∨ p.1.2 = e₁.1
        · rw [(hsame_set p.1 hp1 hp12.symm hp1_in.1 hp1_in.2).1 hhas,
            (hsame_set q.1 hq1 hq12.symm hq1_in.1 hq1_in.2).1 (hbool.mp hhas)]
        · rw [(hsame_set p.1 hp1 hp12.symm hp1_in.1 hp1_in.2).2 hhas,
            (hsame_set q.1 hq1 hq12.symm hq1_in.1 hq1_in.2).2 (fun h => hhas (hbool.mpr h))]
      have heq2 : p.2 = q.2 := by
        apply upperPairs_eq_of_pair_eq hp2 hq2
        by_cases hhas : p.1.1 = e₁.1 ∨ p.1.2 = e₁.1
        · have hp2_no : ¬(p.2.1 = e₁.1 ∨ p.2.2 = e₁.1) := fun h2 =>
            hp23 (upperPairs_eq_of_pair_eq hp1 hp2
              (((hsame_set p.1 hp1 hp12.symm hp1_in.1 hp1_in.2).1 hhas).trans
                ((hsame_set p.2 hp2 hp13.symm hp2_in.1 hp2_in.2).1 h2).symm))
          have hq2_no : ¬(q.2.1 = e₁.1 ∨ q.2.2 = e₁.1) := fun h2 =>
            hq23 (upperPairs_eq_of_pair_eq hq1 hq2
              (((hsame_set q.1 hq1 hq12.symm hq1_in.1 hq1_in.2).1 (hbool.mp hhas)).trans
                ((hsame_set q.2 hq2 hq13.symm hq2_in.1 hq2_in.2).1 h2).symm))
          rw [(hsame_set p.2 hp2 hp13.symm hp2_in.1 hp2_in.2).2 hp2_no,
            (hsame_set q.2 hq2 hq13.symm hq2_in.1 hq2_in.2).2 hq2_no]
        · have hp2_yes : p.2.1 = e₁.1 ∨ p.2.2 = e₁.1 := by
            by_contra h2
            exact hp23 (upperPairs_eq_of_pair_eq hp1 hp2
              (((hsame_set p.1 hp1 hp12.symm hp1_in.1 hp1_in.2).2 hhas).trans
                ((hsame_set p.2 hp2 hp13.symm hp2_in.1 hp2_in.2).2 h2).symm))
          have hq2_yes : q.2.1 = e₁.1 ∨ q.2.2 = e₁.1 := by
            by_contra h2
            exact hq23 (upperPairs_eq_of_pair_eq hq1 hq2
              (((hsame_set q.1 hq1 hq12.symm hq1_in.1 hq1_in.2).2 (fun h => hhas (hbool.mpr h))).trans
                ((hsame_set q.2 hq2 hq13.symm hq2_in.1 hq2_in.2).2 h2).symm))
          rw [(hsame_set p.2 hp2 hp13.symm hp2_in.1 hp2_in.2).1 hp2_yes,
            (hsame_set q.2 hq2 hq13.symm hq2_in.1 hq2_in.2).1 hq2_yes]
      exact Prod.ext heq1 heq2
    calc ∑ p ∈ Good,
          (w e₁.1 * w e₁.2 * (w p.1.1 * w p.1.2) * (w p.2.1 * w p.2.2)) *
            (∫ ω, (∏ t : Fin 3, hashInd h (![e₁, p.1, p.2] t) ω) ∂μ)
        ≤ ∑ p ∈ Good, (1 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2 * w (key p).1 ^ 2) :=
          Finset.sum_le_sum hle_key
      _ = ∑ kb ∈ Good.image key,
            (1 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2 * w kb.1 ^ 2) :=
          (Finset.sum_image (f := fun kb : Fin m × Bool =>
            (1 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2 * w kb.1 ^ 2))
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ kb ∈ (Finset.univ : Finset (Fin m × Bool)),
            (1 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2 * w kb.1 ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ = (2 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) * (∑ c : Fin m, w c ^ 2) := by
          rw [Fintype.sum_prod_type]
          simp only [Fintype.sum_bool]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by ring
  have htot := Finset.sum_le_sum hinner
  have hsum_simp : ∑ e₁ ∈ upperPairs m,
        (2 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) * (∑ c : Fin m, w c ^ 2) =
      (1 / (B : ℝ) ^ 2) * (∑ c : Fin m, w c ^ 2) *
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by
    have h2 := two_mul_sum_upperPairs (fun j => w j ^ 2)
    have hpow4 : (∑ j : Fin m, (w j ^ 2) ^ 2) = ∑ j : Fin m, w j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hpow4] at h2
    calc ∑ e₁ ∈ upperPairs m, (2 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) * (∑ c : Fin m, w c ^ 2)
        = (1 / (B : ℝ) ^ 2 * ∑ c : Fin m, w c ^ 2) * (2 * ∑ e₁ ∈ upperPairs m, w e₁.1 ^ 2 * w e₁.2 ^ 2) := by
          rw [Finset.mul_sum (a := (2 : ℝ)), Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₁ _ => by ring
      _ = (1 / (B : ℝ) ^ 2) * (∑ c : Fin m, w c ^ 2) *
            ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by rw [h2]
  calc 8 * ∑ e₁ ∈ upperPairs m, ∫ ω, (∑ e₂ ∈ upperPairs m, ∑ e₃ ∈ upperPairs m,
          (w e₁.1 * w e₁.2 * (w e₂.1 * w e₂.2) * (w e₃.1 * w e₃.2)) *
            (∏ t : Fin 3, hashInd h (![e₁, e₂, e₃] t) ω * signPair σ (![e₁, e₂, e₃] t) ω)) ∂μ
      ≤ 8 * ∑ e₁ ∈ upperPairs m, (2 / (B : ℝ) ^ 2) * (w e₁.1 ^ 2 * w e₁.2 ^ 2) * (∑ c : Fin m, w c ^ 2) :=
        mul_le_mul_of_nonneg_left htot (by norm_num)
    _ = (8 / (B : ℝ) ^ 2) * (∑ j : Fin m, w j ^ 2) *
          ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) := by
        rw [hsum_simp]; ring

/-! ### 7. Fourth central moment: `E[Δ⁴] ≤ (8/B)(S₄² - S₈) + (12/B² + 48/B³)(S₂² - S₄)²` -/

/-- Four edges in `upperPairs m` with all even degrees either pair up or are pairwise distinct. -/
private theorem even_edgeDeg_four_cases {m : ℕ} {e₁ e₂ e₃ e₄ : Fin m × Fin m}
    (he₁ : e₁ ∈ upperPairs m) (he₂ : e₂ ∈ upperPairs m)
    (he₃ : e₃ ∈ upperPairs m) (he₄ : e₄ ∈ upperPairs m)
    (hall : ∀ v : Fin m, Even (edgeDeg ![e₁, e₂, e₃, e₄] v)) :
    (e₁ = e₂ ∧ e₃ = e₄) ∨ (e₁ = e₃ ∧ e₂ = e₄) ∨ (e₁ = e₄ ∧ e₂ = e₃) ∨
    (e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₁ ≠ e₄ ∧ e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₃ ≠ e₄) := by
  have hE : ∀ v, Even (pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v + pairDeg e₄ v) := fun v => by
    simpa [edgeDeg_four] using hall v
  have hpair : ∀ a b c d : Fin m × Fin m, c ∈ upperPairs m → d ∈ upperPairs m →
      (∀ v, Even (pairDeg a v + pairDeg b v + pairDeg c v + pairDeg d v)) → a = b → c = d := by
    intro a b c d hc hd hEv hab
    subst hab
    rw [← even_edgeDeg_two_iff hc hd]
    intro v
    obtain ⟨k, hk⟩ := hEv v
    rw [edgeDeg_two]
    exact ⟨k - pairDeg a v, by omega⟩
  by_cases h12 : e₁ = e₂
  · exact Or.inl ⟨h12, hpair e₁ e₂ e₃ e₄ he₃ he₄ hE h12⟩
  by_cases h13 : e₁ = e₃
  · exact Or.inr (Or.inl ⟨h13, hpair e₁ e₃ e₂ e₄ he₂ he₄
      (fun v => by obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩) h13⟩)
  by_cases h14 : e₁ = e₄
  · exact Or.inr (Or.inr (Or.inl ⟨h14, hpair e₁ e₄ e₂ e₃ he₂ he₃
      (fun v => by obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩) h14⟩))
  by_cases h23 : e₂ = e₃
  · exact (h14 (hpair e₂ e₃ e₁ e₄ he₁ he₄
      (fun v => by obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩) h23)).elim
  by_cases h24 : e₂ = e₄
  · exact (h13 (hpair e₂ e₄ e₁ e₃ he₁ he₃
      (fun v => by obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩) h24)).elim
  by_cases h34 : e₃ = e₄
  · exact (h12 (hpair e₃ e₄ e₁ e₂ he₁ he₂
      (fun v => by obtain ⟨k, hk⟩ := hE v; exact ⟨k, by omega⟩) h34)).elim
  exact Or.inr (Or.inr (Or.inr ⟨h12, h13, h14, h23, h24, h34⟩))

/-- Four pairwise distinct edges in `upperPairs m` with all even vertex degrees form a 4-cycle on
4 distinct vertices. -/
private theorem four_cycle_props {m : ℕ} {e₁ e₂ e₃ e₄ : Fin m × Fin m}
    (he₁ : e₁ ∈ upperPairs m) (he₂ : e₂ ∈ upperPairs m)
    (he₃ : e₃ ∈ upperPairs m) (he₄ : e₄ ∈ upperPairs m)
    (hall : ∀ v : Fin m, Even (edgeDeg ![e₁, e₂, e₃, e₄] v))
    (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h14 : e₁ ≠ e₄)
    (h23 : e₂ ≠ e₃) (h24 : e₂ ≠ e₄) (h34 : e₃ ≠ e₄) :
    let V : Finset (Fin m) := {e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, e₄.1, e₄.2}
    V.card = 4 ∧
    (∀ v : Fin m, edgeDeg ![e₁, e₂, e₃, e₄] v = if v ∈ V then 2 else 0) ∧
    (∀ {B : ℕ} (h : Fin m → Fin B),
      (h e₁.1 = h e₁.2 ∧ h e₂.1 = h e₂.2 ∧ h e₃.1 = h e₃.2 ∧ h e₄.1 = h e₄.2) →
      ∃ r : Fin B, ∀ v ∈ V, h v = r) ∧
    (Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2} ∨
     Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₃.1, e₃.2} ∨
     Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₄.1, e₄.2}) := by
  intro V
  have hlt1 := mem_upperPairs.mp he₁
  have hlt2 := mem_upperPairs.mp he₂
  have hlt3 := mem_upperPairs.mp he₃
  have hlt4 := mem_upperPairs.mp he₄
  have hE : ∀ v, Even (pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v + pairDeg e₄ v) := fun v => by
    simpa [edgeDeg_four] using hall v
  have hno4 : ∀ v : Fin m, edgeDeg ![e₁, e₂, e₃, e₄] v ≠ 4 := by
    intro v hv4
    rw [edgeDeg_four] at hv4
    have hc1 := pairDeg_le_one he₁ v; have hc2 := pairDeg_le_one he₂ v
    have hc3 := pairDeg_le_one he₃ v; have hc4 := pairDeg_le_one he₄ v
    have h1 : pairDeg e₁ v = 1 := by omega
    have h2 : pairDeg e₂ v = 1 := by omega
    have h3 : pairDeg e₃ v = 1 := by omega
    have h4 : pairDeg e₄ v = 1 := by omega
    rw [pairDeg_eq_one_iff he₁] at h1; rw [pairDeg_eq_one_iff he₂] at h2
    rw [pairDeg_eq_one_iff he₃] at h3; rw [pairDeg_eq_one_iff he₄] at h4
    let u := if e₁.1 = v then e₁.2 else e₁.1
    have h1u : pairDeg e₁ u = 1 := (pairDeg_eq_one_iff he₁ u).mpr (by simp only [u]; split_ifs <;> simp)
    have hnot_u : ∀ e : Fin m × Fin m, e ∈ upperPairs m → e ≠ e₁ → (e.1 = v ∨ e.2 = v) →
        pairDeg e u = 0 := by
      intro e he hne hv
      rw [pairDeg_eq_zero_iff]
      have helt := mem_upperPairs.mp he
      constructor
      · intro hu; apply hne; ext
        · rcases hv with hv | hv <;> rcases h1 with h1' | h1' <;> simp only [u] at hu <;>
            split_ifs at hu <;> omega
        · rcases hv with hv | hv <;> rcases h1 with h1' | h1' <;> simp only [u] at hu <;>
            split_ifs at hu <;> omega
      · intro hu; apply hne; ext
        · rcases hv with hv | hv <;> rcases h1 with h1' | h1' <;> simp only [u] at hu <;>
            split_ifs at hu <;> omega
        · rcases hv with hv | hv <;> rcases h1 with h1' | h1' <;> simp only [u] at hu <;>
            split_ifs at hu <;> omega
    have hu2 := hnot_u e₂ he₂ h12.symm h2
    have hu3 := hnot_u e₃ he₃ h13.symm h3
    have hu4 := hnot_u e₄ he₄ h14.symm h4
    obtain ⟨k, hk⟩ := hE u
    omega
  have hdeg : ∀ v : Fin m, edgeDeg ![e₁, e₂, e₃, e₄] v = if v ∈ V then 2 else 0 := by
    intro v
    obtain ⟨k, hk⟩ := hE v
    have h1 := pairDeg_le_one he₁ v; have h2 := pairDeg_le_one he₂ v
    have h3 := pairDeg_le_one he₃ v; have h4 := pairDeg_le_one he₄ v
    have hne4 := hno4 v
    rw [edgeDeg_four] at hne4 ⊢
    by_cases hv : v ∈ V
    · rw [if_pos hv]
      have hpos : 0 < pairDeg e₁ v + pairDeg e₂ v + pairDeg e₃ v + pairDeg e₄ v := by
        by_contra h0
        have z1 : pairDeg e₁ v = 0 := by omega
        have z2 : pairDeg e₂ v = 0 := by omega
        have z3 : pairDeg e₃ v = 0 := by omega
        have z4 : pairDeg e₄ v = 0 := by omega
        rw [pairDeg_eq_zero_iff] at z1 z2 z3 z4
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
      omega
    · rw [if_neg hv]
      simp only [V, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have z1 : pairDeg e₁ v = 0 := (pairDeg_eq_zero_iff v).mpr ⟨Ne.symm hv.1, Ne.symm hv.2.1⟩
      have z2 : pairDeg e₂ v = 0 := (pairDeg_eq_zero_iff v).mpr ⟨Ne.symm hv.2.2.1, Ne.symm hv.2.2.2.1⟩
      have z3 : pairDeg e₃ v = 0 := (pairDeg_eq_zero_iff v).mpr ⟨Ne.symm hv.2.2.2.2.1, Ne.symm hv.2.2.2.2.2.1⟩
      have z4 : pairDeg e₄ v = 0 := (pairDeg_eq_zero_iff v).mpr ⟨Ne.symm hv.2.2.2.2.2.2.1, Ne.symm hv.2.2.2.2.2.2.2⟩
      omega
  have hV4 : V.card = 4 := by
    have hsum : ∑ v : Fin m, edgeDeg ![e₁, e₂, e₃, e₄] v = 8 := by
      simp_rw [edgeDeg_four, Finset.sum_add_distrib, sum_pairDeg]
    simp_rw [hdeg] at hsum
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hdisj : Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₂.1, e₂.2} ∨
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₃.1, e₃.2} ∨
      Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e₄.1, e₄.2} := by
    have hd1 := hdeg e₁.1; rw [if_pos (by simp [V]), edgeDeg_four] at hd1
    have hd2 := hdeg e₁.2; rw [if_pos (by simp [V]), edgeDeg_four] at hd2
    have hp11 : pairDeg e₁ e₁.1 = 1 := (pairDeg_eq_one_iff he₁ e₁.1).mpr (Or.inl rfl)
    have hp12 : pairDeg e₁ e₁.2 = 1 := (pairDeg_eq_one_iff he₁ e₁.2).mpr (Or.inr rfl)
    have hhit : ∀ e : Fin m × Fin m, e ∈ upperPairs m → e ≠ e₁ →
        pairDeg e e₁.1 + pairDeg e e₁.2 ≤ 1 := by
      intro e he hne
      have ha := pairDeg_le_one he e₁.1; have hb := pairDeg_le_one he e₁.2
      by_contra hgt
      have h1 : pairDeg e e₁.1 = 1 := by omega
      have h2 : pairDeg e e₁.2 = 1 := by omega
      rw [pairDeg_eq_one_iff he] at h1 h2
      have helt := mem_upperPairs.mp he
      apply hne; ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    have h2 := hhit e₂ he₂ h12.symm
    have h3 := hhit e₃ he₃ h13.symm
    have h4 := hhit e₄ he₄ h14.symm
    have hzero : (pairDeg e₂ e₁.1 + pairDeg e₂ e₁.2 = 0) ∨
        (pairDeg e₃ e₁.1 + pairDeg e₃ e₁.2 = 0) ∨
        (pairDeg e₄ e₁.1 + pairDeg e₄ e₁.2 = 0) := by omega
    have mkDisj : ∀ e : Fin m × Fin m, pairDeg e e₁.1 + pairDeg e e₁.2 = 0 →
        Disjoint ({e₁.1, e₁.2} : Finset (Fin m)) {e.1, e.2} := by
      intro e hz
      have z1 : pairDeg e e₁.1 = 0 := by omega
      have z2 : pairDeg e e₁.2 = 0 := by omega
      rw [pairDeg_eq_zero_iff] at z1 z2
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact z1.1 h.symm
      · exact z1.2 h.symm
      · exact z2.1 h.symm
      · exact z2.2 h.symm
    rcases hzero with h | h | h
    · exact Or.inl (mkDisj e₂ h)
    · exact Or.inr (Or.inl (mkDisj e₃ h))
    · exact Or.inr (Or.inr (mkDisj e₄ h))
  have hconn : ∀ {B : ℕ} (h : Fin m → Fin B),
      (h e₁.1 = h e₁.2 ∧ h e₂.1 = h e₂.2 ∧ h e₃.1 = h e₃.2 ∧ h e₄.1 = h e₄.2) →
      ∃ r : Fin B, ∀ v ∈ V, h v = r := by
    intro B h ⟨hh1, hh2, hh3, hh4⟩
    refine ⟨h e₁.1, fun v hv => ?_⟩
    by_contra hne
    let C := V.filter fun x => h x = h e₁.1
    let D := V.filter fun x => h x ≠ h e₁.1
    have hC2 : 2 ≤ C.card := by
      have hsub : ({e₁.1, e₁.2} : Finset (Fin m)) ⊆ C := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [C, Finset.mem_filter]
        rcases hx with rfl | rfl
        · exact ⟨by simp [V], rfl⟩
        · exact ⟨by simp [V], hh1.symm⟩
      calc 2 = ({e₁.1, e₁.2} : Finset (Fin m)).card := (Finset.card_pair hlt1.ne).symm
        _ ≤ C.card := Finset.card_le_card hsub
    have hCD : C.card + D.card = 4 := by
      rw [← hV4]; exact Finset.card_filter_add_card_filter_not _
    have hdv := hdeg v; rw [if_pos hv, edgeDeg_four] at hdv
    let Einc := ({e₁, e₂, e₃, e₄} : Finset (Fin m × Fin m)).filter fun e => e.1 = v ∨ e.2 = v
    have hEcard : Einc.card = 2 := by
      have h1 : ∀ e ∈ ({e₁, e₂, e₃, e₄} : Finset (Fin m × Fin m)),
          pairDeg e v = if e.1 = v ∨ e.2 = v then 1 else 0 := by
        intro e he
        have heP : e ∈ upperPairs m := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl | rfl | rfl <;> assumption
        by_cases hv' : e.1 = v ∨ e.2 = v
        · rw [if_pos hv']; exact (pairDeg_eq_one_iff heP v).mpr hv'
        · rw [if_neg hv']; push Not at hv'; exact (pairDeg_eq_zero_iff v).mpr hv'
      have hsumE : ∑ e ∈ ({e₁, e₂, e₃, e₄} : Finset (Fin m × Fin m)), pairDeg e v = 2 := by
        rw [Finset.sum_insert (by simp [h12, h13, h14]),
          Finset.sum_insert (by simp [h23, h24]),
          Finset.sum_insert (by simp [h34]),
          Finset.sum_singleton]
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_boole] at hsumE
      exact_mod_cast hsumE
    obtain ⟨ea, eb, hab_ne, hEpair⟩ := Finset.card_eq_two.mp hEcard
    have hea : ea ∈ Einc := hEpair ▸ Finset.mem_insert_self _ _
    have heb : eb ∈ Einc := hEpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    let other : Fin m × Fin m → Fin m := fun e => if e.1 = v then e.2 else e.1
    have hother_props : ∀ e ∈ Einc, other e ≠ v ∧ other e ∈ D := by
      intro e he
      simp only [Einc, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at he
      obtain ⟨he_mem, he_v⟩ := he
      have helt : e.1 < e.2 := by rcases he_mem with rfl | rfl | rfl | rfl <;> assumption
      have hhe : h e.1 = h e.2 := by rcases he_mem with rfl | rfl | rfl | rfl <;> assumption
      have heV : e.1 ∈ V ∧ e.2 ∈ V := by rcases he_mem with rfl | rfl | rfl | rfl <;> simp [V]
      refine ⟨by simp only [other]; split_ifs <;> omega, ?_⟩
      simp only [D, Finset.mem_filter, other]
      split_ifs with h1
      · refine ⟨heV.2, ?_⟩; rw [← hhe, h1]; exact hne
      · have h2 : e.2 = v := he_v.resolve_left h1
        refine ⟨heV.1, ?_⟩; rw [hhe, h2]; exact hne
    have hua := hother_props ea hea
    have hub := hother_props eb heb
    have huab : other ea ≠ other eb := by
      intro heq; apply hab_ne
      simp only [Einc, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hea heb
      have hlta : ea.1 < ea.2 := by rcases hea.1 with rfl | rfl | rfl | rfl <;> assumption
      have hltb : eb.1 < eb.2 := by rcases heb.1 with rfl | rfl | rfl | rfl <;> assumption
      simp only [other] at heq
      rcases hea.2 with ha | ha <;> rcases heb.2 with hb | hb <;>
        split_ifs at heq <;> (ext <;> omega)
    have hD3 : 3 ≤ D.card := by
      have hsub : ({v, other ea, other eb} : Finset (Fin m)) ⊆ D := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hv, hne⟩
        · exact hua.2
        · exact hub.2
      calc 3 = ({v, other ea, other eb} : Finset (Fin m)).card := by
            rw [Finset.card_insert_of_notMem (by simp [hua.1.symm, hub.1.symm]),
              Finset.card_pair huab]
        _ ≤ D.card := Finset.card_le_card hsub
    omega
  exact ⟨hV4, hdeg, hconn, hdisj⟩

private abbrev QuadEdge (m : ℕ) :=
  ((Fin m × Fin m) × (Fin m × Fin m)) × ((Fin m × Fin m) × (Fin m × Fin m))

private def quadEof {m : ℕ} (q : QuadEdge m) : Fin 4 → Fin m × Fin m :=
  ![q.1.1, q.1.2, q.2.1, q.2.2]

private def quadWof {m : ℕ} (w : Fin m → ℝ) (q : QuadEdge m) : ℝ :=
  w q.1.1.1 * w q.1.1.2 * (w q.1.2.1 * w q.1.2.2) *
    ((w q.2.1.1 * w q.2.1.2) * (w q.2.2.1 * w q.2.2.2))

/-- Fourth-power expansion of `knDelta h σ w` over `Q = (P ×ˢ P) ×ˢ (P ×ˢ P)`. -/
private theorem knDelta_fourth_eq {Ω : Type*} {B m : ℕ} (h : Fin m → Ω → Fin B)
    (σ : Fin m → Ω → ℤ) (w : Fin m → ℝ) (ω : Ω) :
    (knDelta h σ w ω) ^ 4 =
      16 * ∑ q ∈ (upperPairs m ×ˢ upperPairs m) ×ˢ (upperPairs m ×ˢ upperPairs m),
        quadWof w q * (∏ t : Fin 4, hashInd h (quadEof q t) ω * signPair σ (quadEof q t) ω) := by
  simp only [knDelta, mul_pow]
  congr 1
  · norm_num
  · let f : Fin m × Fin m → ℝ := fun e => hashInd h e ω * signPair σ e ω * (w e.1 * w e.2)
    have h2 : (∑ e ∈ upperPairs m, f e) * (∑ e ∈ upperPairs m, f e) =
        ∑ p ∈ upperPairs m ×ˢ upperPairs m, f p.1 * f p.2 := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
    have h4 : (∑ e ∈ upperPairs m, f e) ^ 4 =
        ((∑ e ∈ upperPairs m, f e) * (∑ e ∈ upperPairs m, f e)) *
        ((∑ e ∈ upperPairs m, f e) * (∑ e ∈ upperPairs m, f e)) := by ring
    change (∑ e ∈ upperPairs m, f e) ^ 4 = _
    rw [h4, h2, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f, quadWof, quadEof, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring

private def pairDisj {m : ℕ} (a b : Fin m × Fin m) : Prop :=
  a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2

private instance {m : ℕ} (a b : Fin m × Fin m) : Decidable (pairDisj a b) := by
  unfold pairDisj; infer_instance

private theorem pairDisj_iff_disjoint {m : ℕ} (a b : Fin m × Fin m) :
    pairDisj a b ↔ Disjoint ({a.1, a.2} : Finset (Fin m)) {b.1, b.2} := by
  rw [Finset.disjoint_left]
  simp only [pairDisj, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ x (rfl | rfl) (h | h)
    · exact h1 h
    · exact h2 h
    · exact h3 h
    · exact h4 h
  · intro hd
    exact ⟨fun h => hd (Or.inl rfl) (Or.inl h),
      fun h => hd (Or.inl rfl) (Or.inr h),
      fun h => hd (Or.inr rfl) (Or.inl h),
      fun h => hd (Or.inr rfl) (Or.inr h)⟩

private def oppSlot {m : ℕ} (q : QuadEdge m) : Fin 3 :=
  if pairDisj q.1.1 q.1.2 then 0
  else if pairDisj q.1.1 q.2.1 then 1
  else 2

private def oppEdge {m : ℕ} (q : QuadEdge m) : Fin m × Fin m :=
  if oppSlot q = 0 then q.1.2 else if oppSlot q = 1 then q.2.1 else q.2.2

private def remFirst {m : ℕ} (q : QuadEdge m) : Fin m × Fin m :=
  if oppSlot q = 0 then q.2.1 else q.1.2

private def remSecond {m : ℕ} (q : QuadEdge m) : Fin m × Fin m :=
  if oppSlot q = 2 then q.2.1 else q.2.2

private def key4 {m : ℕ} (q : QuadEdge m) :
    ((Fin m × Fin m) × (Fin m × Fin m)) × (Fin 3 × Bool × Bool) :=
  ((q.1.1, oppEdge q),
   (oppSlot q,
    decide (q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2),
    decide ((oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2)))

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem oppEdge_disjoint {m : ℕ} (q : QuadEdge m)
    (hdisj : Disjoint ({q.1.1.1, q.1.1.2} : Finset (Fin m)) {q.1.2.1, q.1.2.2} ∨
      Disjoint ({q.1.1.1, q.1.1.2} : Finset (Fin m)) {q.2.1.1, q.2.1.2} ∨
      Disjoint ({q.1.1.1, q.1.1.2} : Finset (Fin m)) {q.2.2.1, q.2.2.2}) :
    Disjoint ({q.1.1.1, q.1.1.2} : Finset (Fin m)) {(oppEdge q).1, (oppEdge q).2} := by
  by_cases h0 : pairDisj q.1.1 q.1.2
  · have hs : oppSlot q = 0 := if_pos h0
    rw [oppEdge, if_pos hs]
    exact (pairDisj_iff_disjoint _ _).mp h0
  · by_cases h1 : pairDisj q.1.1 q.2.1
    · have hs : oppSlot q = 1 := by simp only [oppSlot, if_neg h0, if_pos h1]
      rw [oppEdge, if_neg (by rw [hs]; decide), if_pos hs]
      exact (pairDisj_iff_disjoint _ _).mp h1
    · have hs : oppSlot q = 2 := by simp only [oppSlot, if_neg h0, if_neg h1]
      rw [oppEdge, if_neg (by rw [hs]; decide), if_neg (by rw [hs]; decide)]
      rcases hdisj with hd | hd | hd
      · exact (h0 ((pairDisj_iff_disjoint _ _).mpr hd)).elim
      · exact (h1 ((pairDisj_iff_disjoint _ _).mpr hd)).elim
      · exact hd

/-- Spec of `remFirst` and `remSecond` for a 4-cycle `q`, giving injectivity of `key4`. -/
private theorem four_cycle_rem_spec {m : ℕ} (q : QuadEdge m)
    (he1 : q.1.1 ∈ upperPairs m) (he2 : q.1.2 ∈ upperPairs m)
    (he3 : q.2.1 ∈ upperPairs m) (he4 : q.2.2 ∈ upperPairs m)
    (hall : ∀ v : Fin m, Even (edgeDeg (quadEof q) v))
    (h12 : q.1.1 ≠ q.1.2) (h13 : q.1.1 ≠ q.2.1) (h14 : q.1.1 ≠ q.2.2)
    (h23 : q.1.2 ≠ q.2.1) (h24 : q.1.2 ≠ q.2.2) (h34 : q.2.1 ≠ q.2.2) :
    remFirst q ∈ upperPairs m ∧ remSecond q ∈ upperPairs m ∧
    ({(remFirst q).1, (remFirst q).2} : Finset (Fin m)) =
      {if q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 then q.1.1.1 else q.1.1.2,
       if (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2
         then (oppEdge q).1 else (oppEdge q).2} ∧
    ({(remSecond q).1, (remSecond q).2} : Finset (Fin m)) =
      {if q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 then q.1.1.2 else q.1.1.1,
       if (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2
         then (oppEdge q).2 else (oppEdge q).1} := by
  obtain ⟨hV4, hdeg, _, hdisj⟩ :=
    four_cycle_props he1 he2 he3 he4 hall h12 h13 h14 h23 h24 h34
  let V : Finset (Fin m) :=
    {q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2}
  change V.card = 4 at hV4
  have hopp_mem : oppEdge q ∈ upperPairs m := by simp only [oppEdge]; split_ifs <;> assumption
  have hrf_mem : remFirst q ∈ upperPairs m := by simp only [remFirst]; split_ifs <;> assumption
  have hrs_mem : remSecond q ∈ upperPairs m := by simp only [remSecond]; split_ifs <;> assumption
  have hopp_disj := oppEdge_disjoint q hdisj
  have hV_eq : V = ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} := by
    have hsub : ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} ⊆ V := by
      intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [oppEdge] at hx
      rcases hx with (rfl | rfl) | hx
      · simp [V]
      · simp [V]
      · split_ifs at hx <;> rcases hx with rfl | rfl <;> simp [V]
    have hcard : (({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2}).card = 4 := by
      rw [Finset.card_union_of_disjoint hopp_disj,
        Finset.card_pair (mem_upperPairs.mp he1).ne,
        Finset.card_pair (mem_upperPairs.mp hopp_mem).ne]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hpd := (pairDisj_iff_disjoint q.1.1 (oppEdge q)).mpr hopp_disj
  obtain ⟨hxy1, hxy2, hxy3, hxy4⟩ := hpd
  have hne1 : q.1.1.1 ≠ q.1.1.2 := (mem_upperPairs.mp he1).ne
  have hneo : (oppEdge q).1 ≠ (oppEdge q).2 := (mem_upperPairs.mp hopp_mem).ne
  have hdeg_rem : ∀ v ∈ V, pairDeg (remFirst q) v + pairDeg (remSecond q) v = 1 := by
    intro v hv
    have hd := hdeg v; rw [if_pos hv, edgeDeg_four] at hd
    have he1_opp : pairDeg q.1.1 v + pairDeg (oppEdge q) v = 1 := by
      have hv' : v ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} :=
        hV_eq ▸ hv
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with (rfl | rfl) | (rfl | rfl)
      · simp [pairDeg, hne1.symm, hxy1.symm, hxy2.symm]
      · simp [pairDeg, hne1, hxy3.symm, hxy4.symm]
      · simp [pairDeg, hxy1, hxy3, hneo.symm]
      · simp [pairDeg, hxy2, hxy4, hneo]
    have hperm : pairDeg (oppEdge q) v + pairDeg (remFirst q) v + pairDeg (remSecond q) v =
        pairDeg q.1.2 v + pairDeg q.2.1 v + pairDeg q.2.2 v := by
      rcases fin3_cases (oppSlot q) with hs | hs | hs <;>
        (simp [oppEdge, remFirst, remSecond, hs]; try omega)
    omega
  have hrf_ne1 : remFirst q ≠ q.1.1 := by
    simp only [remFirst]; split_ifs <;> [exact h13.symm; exact h12.symm]
  have hrf_neo : remFirst q ≠ oppEdge q := by
    rcases fin3_cases (oppSlot q) with hs | hs | hs <;>
      (simp only [remFirst, oppEdge, hs]; norm_num)
    · exact h23.symm
    · exact h23
    · exact h24
  have hrf_inV : (remFirst q).1 ∈ V ∧ (remFirst q).2 ∈ V := by
    simp only [remFirst]; split_ifs <;> simp [V]
  have hrs_inV : (remSecond q).1 ∈ V ∧ (remSecond q).2 ∈ V := by
    simp only [remSecond]; split_ifs <;> simp [V]
  have hrf_cross :
      ((remFirst q).1 ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∧
       (remFirst q).2 ∈ ({(oppEdge q).1, (oppEdge q).2} : Finset (Fin m))) ∨
      ((remFirst q).2 ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∧
       (remFirst q).1 ∈ ({(oppEdge q).1, (oppEdge q).2} : Finset (Fin m))) := by
    have h1' : (remFirst q).1 ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} :=
      hV_eq ▸ hrf_inV.1
    have h2' : (remFirst q).2 ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} :=
      hV_eq ▸ hrf_inV.2
    have h1 := Finset.mem_union.mp h1'
    have h2 := Finset.mem_union.mp h2'
    have hlt_rf := mem_upperPairs.mp hrf_mem
    have hlt_e1 := mem_upperPairs.mp he1
    have hlt_op := mem_upperPairs.mp hopp_mem
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; apply hrf_ne1
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exfalso; apply hrf_neo
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      ext <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega
  have hrf_set : ({(remFirst q).1, (remFirst q).2} : Finset (Fin m)) =
      {if q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 then q.1.1.1 else q.1.1.2,
       if (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2
         then (oppEdge q).1 else (oppEdge q).2} := by
    rcases hrf_cross with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb <;>
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      (ext z; simp only [Finset.mem_insert, Finset.mem_singleton, ha, hb,
        hne1, hneo, hxy1, hxy1.symm, hxy2, hxy3.symm, or_true, or_false, ↓reduceIte];
       try exact or_comm)
  have hrs_set : ({(remSecond q).1, (remSecond q).2} : Finset (Fin m)) =
      {if q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 then q.1.1.2 else q.1.1.1,
       if (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2
         then (oppEdge q).2 else (oppEdge q).1} := by
    have hmem_rs : ∀ v ∈ V, v ∈ ({(remSecond q).1, (remSecond q).2} : Finset (Fin m)) ↔
        v ∉ ({(remFirst q).1, (remFirst q).2} : Finset (Fin m)) := by
      intro v hv
      have hdr := hdeg_rem v hv
      have h1 := pairDeg_le_one hrf_mem v
      have h2 := pairDeg_le_one hrs_mem v
      constructor
      · intro hmem hmemf
        have hr1 : pairDeg (remSecond q) v = 1 :=
          (pairDeg_eq_one_iff hrs_mem v).mpr (by simpa [eq_comm] using hmem)
        have hf1 : pairDeg (remFirst q) v = 1 :=
          (pairDeg_eq_one_iff hrf_mem v).mpr (by simpa [eq_comm] using hmemf)
        omega
      · intro hnotf
        have hf0 : pairDeg (remFirst q) v = 0 :=
          (pairDeg_eq_zero_iff v).mpr (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotf
            exact ⟨Ne.symm hnotf.1, Ne.symm hnotf.2⟩)
        have hr1 : pairDeg (remSecond q) v = 1 := by omega
        have hdis := (pairDeg_eq_one_iff hrs_mem v).mp hr1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hdis.imp Eq.symm Eq.symm
    ext z
    by_cases hzV : z ∈ V
    · rw [hmem_rs z hzV, hrf_set]
      have hz' : z ∈ ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} :=
        hV_eq ▸ hzV
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      by_cases b1 : q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 <;>
        by_cases b2 : (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2 <;>
        (simp only [b1, b2, ↓reduceIte];
         rcases hz' with (rfl | rfl) | (rfl | rfl) <;>
           simp [hne1, hne1.symm, hneo, hneo.symm, hxy1, hxy1.symm, hxy2, hxy2.symm,
             hxy3, hxy3.symm, hxy4, hxy4.symm])
    · have hnotL : z ∉ ({(remSecond q).1, (remSecond q).2} : Finset (Fin m)) := by
        intro hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact hzV hrs_inV.1
        · exact hzV hrs_inV.2
      have hnotR : z ∉ ({if q.1.1.1 = (remFirst q).1 ∨ q.1.1.1 = (remFirst q).2 then q.1.1.2 else q.1.1.1,
          if (oppEdge q).1 = (remFirst q).1 ∨ (oppEdge q).1 = (remFirst q).2
            then (oppEdge q).2 else (oppEdge q).1} : Finset (Fin m)) := by
        intro hm; apply hzV; rw [hV_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> split_ifs <;> simp
      exact iff_of_false hnotL hnotR
  exact ⟨hrf_mem, hrs_mem, hrf_set, hrs_set⟩

/-- Factored bound for the 4-cycle set `S4` in `knDelta_fourth_integral_le`:
`∑ q ∈ S4, term q ≤ (3 / B³) · ((∑ w²)² - ∑ w⁴)²`. -/
private theorem sum_four_cycles_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    let P := upperPairs m
    let Q := (P ×ˢ P) ×ˢ (P ×ˢ P)
    let S4 := Q.filter fun q =>
      (∀ v : Fin m, Even (edgeDeg (quadEof q) v)) ∧
      q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
      q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2
    ∑ q ∈ S4, quadWof w q * (∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ) ≤
      (3 / (B : ℝ) ^ 3) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
  intro P Q S4
  have hkey4_props : ∀ q ∈ S4,
      (key4 q).1 ∈ P ×ˢ P ∧
      quadWof w q * (∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ) =
        (1 / (B : ℝ) ^ 3) *
          (w (key4 q).1.1.1 ^ 2 * w (key4 q).1.1.2 ^ 2 *
           (w (key4 q).1.2.1 ^ 2 * w (key4 q).1.2.2 ^ 2)) := by
    intro q hq
    simp only [S4, Q, Finset.mem_filter, Finset.mem_product] at hq
    obtain ⟨⟨⟨he1, he2⟩, ⟨he3, he4⟩⟩, hall, h12, h13, h14, h23, h24, h34⟩ := hq
    obtain ⟨hV4, hdeg, hconn, hdisj⟩ :=
      four_cycle_props he1 he2 he3 he4 hall h12 h13 h14 h23 h24 h34
    let V : Finset (Fin m) :=
      {q.1.1.1, q.1.1.2, q.1.2.1, q.1.2.2, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2}
    change V.card = 4 at hV4
    have hopp_mem : oppEdge q ∈ P := by simp only [oppEdge]; split_ifs <;> assumption
    have hopp_disj := oppEdge_disjoint q hdisj
    have hV_eq : V = ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} := by
      have hsub : ({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2} ⊆ V := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [oppEdge] at hx
        rcases hx with (rfl | rfl) | hx
        · simp [V]
        · simp [V]
        · split_ifs at hx <;> rcases hx with rfl | rfl <;> simp [V]
      have hcard : (({q.1.1.1, q.1.1.2} : Finset (Fin m)) ∪ {(oppEdge q).1, (oppEdge q).2}).card = 4 := by
        rw [Finset.card_union_of_disjoint hopp_disj,
          Finset.card_pair (mem_upperPairs.mp he1).ne,
          Finset.card_pair (mem_upperPairs.mp hopp_mem).ne]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hhash : ∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ = 1 / (B : ℝ) ^ 3 := by
      have hset : {ω | h q.1.1.1 ω = h q.1.1.2 ω ∧ h q.1.2.1 ω = h q.1.2.2 ω ∧
          h q.2.1.1 ω = h q.2.1.2 ω ∧ h q.2.2.1 ω = h q.2.2.2 ω} =
          {ω | ∃ r : Fin B, ∀ v ∈ V, h v ω = r} := by
        ext ω; simp only [Set.mem_setOf_eq]
        constructor
        · exact fun hEq => hconn (fun v => h v ω) hEq
        · rintro ⟨r, hr⟩
          exact ⟨(hr _ (by simp [V])).trans (hr _ (by simp [V])).symm,
            (hr _ (by simp [V])).trans (hr _ (by simp [V])).symm,
            (hr _ (by simp [V])).trans (hr _ (by simp [V])).symm,
            (hr _ (by simp [V])).trans (hr _ (by simp [V])).symm⟩
      have hprod_eq : (fun ω => ∏ t : Fin 4, hashInd h (quadEof q t) ω) =
          fun ω => if h q.1.1.1 ω = h q.1.1.2 ω ∧ h q.1.2.1 ω = h q.1.2.2 ω ∧
            h q.2.1.1 ω = h q.2.1.2 ω ∧ h q.2.2.1 ω = h q.2.2.2 ω then (1 : ℝ) else 0 := by
        funext ω
        simp only [quadEof, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hashInd]
        by_cases a1 : h q.1.1.1 ω = h q.1.1.2 ω <;>
          by_cases a2 : h q.1.2.1 ω = h q.1.2.2 ω <;>
          by_cases a3 : h q.2.1.1 ω = h q.2.1.2 ω <;>
          by_cases a4 : h q.2.2.1 ω = h q.2.2.2 ω <;>
          simp [a1, a2, a3, a4]
      have hmeas : MeasurableSet {ω | h q.1.1.1 ω = h q.1.1.2 ω ∧ h q.1.2.1 ω = h q.1.2.2 ω ∧
          h q.2.1.1 ω = h q.2.1.2 ω ∧ h q.2.2.1 ω = h q.2.2.2 ω} :=
        ((measurableSet_eq_fun (hB.hash_unif _).measurable (hB.hash_unif _).measurable).inter
          ((measurableSet_eq_fun (hB.hash_unif _).measurable (hB.hash_unif _).measurable).inter
            ((measurableSet_eq_fun (hB.hash_unif _).measurable (hB.hash_unif _).measurable).inter
              (measurableSet_eq_fun (hB.hash_unif _).measurable (hB.hash_unif _).measurable))))
      rw [hprod_eq, integral_ite_one_zero hmeas, hset,
        hB.prob_hash_all_eq hBpos ⟨q.1.1.1, by simp [V]⟩, hV4]
      norm_num
    have hW_eq : quadWof w q = w q.1.1.1 ^ 2 * w q.1.1.2 ^ 2 *
        (w (oppEdge q).1 ^ 2 * w (oppEdge q).2 ^ 2) := by
      have hprod : quadWof w q = ∏ v : Fin m, w v ^ (edgeDeg (quadEof q) v) := by
        rw [← prod_weight_eq_prod_pow w (quadEof q)]
        simp only [quadWof, quadEof, Fin.prod_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring
      rw [hprod]
      have hdeg' : ∀ v : Fin m, w v ^ (edgeDeg (quadEof q) v) = if v ∈ V then w v ^ 2 else 1 := by
        intro v; rw [quadEof, hdeg v]; split_ifs <;> simp
      simp_rw [hdeg', Finset.prod_ite_mem, Finset.univ_inter]
      rw [hV_eq, Finset.prod_union hopp_disj,
        Finset.prod_pair (mem_upperPairs.mp he1).ne,
        Finset.prod_pair (mem_upperPairs.mp hopp_mem).ne]
    refine ⟨Finset.mem_product.mpr ⟨he1, hopp_mem⟩, ?_⟩
    rw [hhash, hW_eq]; simp only [key4]; ring
  have hinj4 : Set.InjOn (key4 (m := m)) S4 := by
    intro q₁ hq₁ q₂ hq₂ heq
    rw [Finset.mem_coe] at hq₁ hq₂
    have he1 : q₁.1.1 = q₂.1.1 := congrArg (fun x => x.1.1) heq
    have hopp : oppEdge q₁ = oppEdge q₂ := congrArg (fun x => x.1.2) heq
    have hslot : oppSlot q₁ = oppSlot q₂ := congrArg (fun x => x.2.1) heq
    have hb1 : (q₁.1.1.1 = (remFirst q₁).1 ∨ q₁.1.1.1 = (remFirst q₁).2) ↔
        (q₂.1.1.1 = (remFirst q₂).1 ∨ q₂.1.1.1 = (remFirst q₂).2) := by
      have h := congrArg (fun x => x.2.2.1) heq
      simp only [key4, decide_eq_decide] at h; exact h
    have hb2 : ((oppEdge q₁).1 = (remFirst q₁).1 ∨ (oppEdge q₁).1 = (remFirst q₁).2) ↔
        ((oppEdge q₂).1 = (remFirst q₂).1 ∨ (oppEdge q₂).1 = (remFirst q₂).2) := by
      have h := congrArg (fun x => x.2.2.2) heq
      simp only [key4, decide_eq_decide] at h; exact h
    simp only [S4, Q, Finset.mem_filter, Finset.mem_product] at hq₁ hq₂
    have hs1 := four_cycle_rem_spec q₁ hq₁.1.1.1 hq₁.1.1.2 hq₁.1.2.1 hq₁.1.2.2 hq₁.2.1
      hq₁.2.2.1 hq₁.2.2.2.1 hq₁.2.2.2.2.1 hq₁.2.2.2.2.2.1 hq₁.2.2.2.2.2.2.1 hq₁.2.2.2.2.2.2.2
    have hs2 := four_cycle_rem_spec q₂ hq₂.1.1.1 hq₂.1.1.2 hq₂.1.2.1 hq₂.1.2.2 hq₂.2.1
      hq₂.2.2.1 hq₂.2.2.2.1 hq₂.2.2.2.2.1 hq₂.2.2.2.2.2.1 hq₂.2.2.2.2.2.2.1 hq₂.2.2.2.2.2.2.2
    have hrf_eq : remFirst q₁ = remFirst q₂ := by
      apply upperPairs_eq_of_pair_eq hs1.1 hs2.1
      rw [hs1.2.2.1, hs2.2.2.1]
      congr 1
      · exact if_congr hb1 (congrArg Prod.fst he1) (congrArg Prod.snd he1)
      · congr 1; exact if_congr hb2 (congrArg Prod.fst hopp) (congrArg Prod.snd hopp)
    have hrs_eq : remSecond q₁ = remSecond q₂ := by
      apply upperPairs_eq_of_pair_eq hs1.2.1 hs2.2.1
      rw [hs1.2.2.2, hs2.2.2.2]
      congr 1
      · exact if_congr hb1 (congrArg Prod.snd he1) (congrArg Prod.fst he1)
      · congr 1; exact if_congr hb2 (congrArg Prod.snd hopp) (congrArg Prod.fst hopp)
    rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩
    rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
    simp only [oppEdge, remFirst, remSecond] at hopp hrf_eq hrs_eq
    simp only at he1
    rcases fin3_cases (oppSlot ((a1, b1), (c1, d1))) with hs | hs | hs <;>
      (have hs' := hslot.symm.trans hs;
       simp [hs, hs'] at hopp hrf_eq hrs_eq;
       simp [he1, hopp, hrf_eq, hrs_eq])
  let target := (P ×ˢ P) ×ˢ (Finset.univ : Finset (Fin 3 × Bool × Bool))
  have hsub4 : S4.image key4 ⊆ target := by
    intro x hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨(hkey4_props q hq).1, Finset.mem_univ _⟩
  have hsum_img : ∑ q ∈ S4, quadWof w q * (∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ) =
      ∑ x ∈ S4.image key4, (1 / (B : ℝ) ^ 3) *
        (w x.1.1.1 ^ 2 * w x.1.1.2 ^ 2 * (w x.1.2.1 ^ 2 * w x.1.2.2 ^ 2)) := by
    rw [Finset.sum_image (fun a ha b hb h => hinj4 ha hb h)]
    exact Finset.sum_congr rfl fun q hq => (hkey4_props q hq).2
  rw [hsum_img]
  have hle4 := Finset.sum_le_sum_of_subset_of_nonneg hsub4
    (f := fun x : ((Fin m × Fin m) × (Fin m × Fin m)) × (Fin 3 × Bool × Bool) =>
      (1 / (B : ℝ) ^ 3) * (w x.1.1.1 ^ 2 * w x.1.1.2 ^ 2 * (w x.1.2.1 ^ 2 * w x.1.2.2 ^ 2)))
    fun _ _ _ => by positivity
  have htot4 : ∑ x ∈ target, (1 / (B : ℝ) ^ 3) *
        (w x.1.1.1 ^ 2 * w x.1.1.2 ^ 2 * (w x.1.2.1 ^ 2 * w x.1.2.2 ^ 2)) =
      (3 / (B : ℝ) ^ 3) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    have h12 : ((3 * (2 * 2) : ℕ) : ℝ) = 12 := by norm_num
    rw [h12, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ← sq]
    have h2 := two_mul_sum_upperPairs (fun j => w j ^ 2)
    have hpow4 : (∑ j : Fin m, (w j ^ 2) ^ 2) = ∑ j : Fin m, w j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hpow4] at h2
    have hsum_eq : ∑ e ∈ P, w e.1 ^ 2 * w e.2 ^ 2 =
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) / 2 := by linarith [h2]
    rw [hsum_eq]; ring
  exact hle4.trans_eq htot4

/-- **Universal 4th central moment upper bound for a Kane–Nelson block:**
`E[Δ⁴] ≤ (8 / B) · (S₄² - S₈) + (12 / B² + 48 / B³) · (S₂² - S₄)²`,
where `S₂ = ∑ w j ^ 2`, `S₄ = ∑ w j ^ 4`, `S₈ = ∑ w j ^ 8`. -/
theorem IsKNBlock.knDelta_fourth_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} (hBpos : 0 < B) {h : Fin m → Ω → Fin B}
    {σ : Fin m → Ω → ℤ} (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) :
    ∫ ω, (knDelta h σ w ω) ^ 4 ∂μ ≤
      (8 / (B : ℝ)) * ((∑ j : Fin m, w j ^ 4) ^ 2 - ∑ j : Fin m, w j ^ 8) +
      (12 / (B : ℝ) ^ 2 + 48 / (B : ℝ) ^ 3) *
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
  let P := upperPairs m
  let Q := (P ×ˢ P) ×ˢ (P ×ˢ P)
  simp_rw [knDelta_fourth_eq]
  rw [integral_const_mul, integral_finsetSum _ fun q _ => integrable_pairTerm hB (quadEof q) _]
  let term : QuadEdge m → ℝ := fun q =>
    quadWof w q * (∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ) *
      (if ∀ v : Fin m, Even (edgeDeg (quadEof q) v) then 1 else 0)
  have heval : (∑ q ∈ Q, ∫ ω, quadWof w q * (∏ t : Fin 4, hashInd h (quadEof q t) ω *
      signPair σ (quadEof q t) ω) ∂μ) = ∑ q ∈ Q, term q := by
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_const_mul, hB.integral_prod_hash_mul_sign]
    simp only [term]; ring
  rw [heval]
  let S0 := Q.filter fun q => q.1.1 = q.1.2 ∧ q.1.2 = q.2.1 ∧ q.2.1 = q.2.2
  let S1 := Q.filter fun q => q.1.1 = q.1.2 ∧ q.2.1 = q.2.2 ∧ q.1.1 ≠ q.2.1
  let S2 := Q.filter fun q => q.1.1 = q.2.1 ∧ q.1.2 = q.2.2 ∧ q.1.1 ≠ q.1.2
  let S3 := Q.filter fun q => q.1.1 = q.2.2 ∧ q.1.2 = q.2.1 ∧ q.1.1 ≠ q.1.2
  let S4 := Q.filter fun q =>
    (∀ v : Fin m, Even (edgeDeg (quadEof q) v)) ∧
    q.1.1 ≠ q.1.2 ∧ q.1.1 ≠ q.2.1 ∧ q.1.1 ≠ q.2.2 ∧
    q.1.2 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2
  have hterm_zero : ∀ q ∈ Q, q ∉ (S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4)))) → term q = 0 := by
    intro q hq hnot
    simp only [term]
    by_cases hall : ∀ v : Fin m, Even (edgeDeg (quadEof q) v)
    · exfalso
      have hq' := hq
      simp only [Q, Finset.mem_product] at hq
      have hcases := even_edgeDeg_four_cases hq.1.1 hq.1.2 hq.2.1 hq.2.2 hall
      apply hnot
      simp only [S0, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hdist
      · by_cases he : q.1.1 = q.2.1
        · exact Or.inl ⟨hq', h1, h1.symm.trans he, h2⟩
        · exact Or.inr (Or.inl ⟨hq', h1, h2, he⟩)
      · by_cases he : q.1.1 = q.1.2
        · exact Or.inl ⟨hq', he, he.symm.trans h1, h1.symm.trans (he.trans h2)⟩
        · exact Or.inr (Or.inr (Or.inl ⟨hq', h1, h2, he⟩))
      · by_cases he : q.1.1 = q.1.2
        · exact Or.inl ⟨hq', he, h2, h2.symm.trans (he.symm.trans h1)⟩
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hq', h1, h2, he⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hq', hall, hdist⟩)))
    · rw [if_neg hall, mul_zero]
  have hsum_part : ∑ q ∈ Q, term q =
      (∑ q ∈ S0, term q) + (∑ q ∈ S1, term q) + (∑ q ∈ S2, term q) +
      (∑ q ∈ S3, term q) + (∑ q ∈ S4, term q) := by
    have hsub : S0 ∪ (S1 ∪ (S2 ∪ (S3 ∪ S4))) ⊆ Q := by
      intro q hq
      simp only [S0, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at hq
      rcases hq with h | h | h | h | h <;> exact h.1
    rw [← Finset.sum_subset hsub hterm_zero]
    have hd0 : Disjoint S0 (S1 ∪ (S2 ∪ (S3 ∪ S4))) := by
      rw [Finset.disjoint_left]; intro q h0 hrest
      simp only [S0, S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h0 hrest
      obtain ⟨_, a1, a2, a3⟩ := h0
      rcases hrest with ⟨_, _, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, _, hne, _⟩
      · exact hne (a1.trans a2)
      · exact hne a1
      · exact hne a1
      · exact hne a1
    have hd1 : Disjoint S1 (S2 ∪ (S3 ∪ S4)) := by
      rw [Finset.disjoint_left]; intro q h1 hrest
      simp only [S1, S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h1 hrest
      obtain ⟨_, a1, _, hne1⟩ := h1
      rcases hrest with ⟨_, _, _, hne⟩ | ⟨_, _, _, hne⟩ | ⟨_, _, hne, _⟩
      · exact hne a1
      · exact hne a1
      · exact hne a1
    have hd2 : Disjoint S2 (S3 ∪ S4) := by
      rw [Finset.disjoint_left]; intro q h2 hrest
      simp only [S2, S3, S4, Finset.mem_union, Finset.mem_filter] at h2 hrest
      obtain ⟨_, a1, a2, hne⟩ := h2
      rcases hrest with ⟨_, b1, b2, _⟩ | ⟨_, _, _, hne', _⟩
      · exact hne (a1.trans b2.symm)
      · exact hne' a1
    have hd3 : Disjoint S3 S4 := by
      rw [Finset.disjoint_left]; intro q h3 h4
      simp only [S3, S4, Finset.mem_filter] at h3 h4
      exact h4.2.2.2.2.1 h3.2.1
    rw [Finset.sum_union hd0, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
    ring
  rw [hsum_part]
  -- (A) `S0`: all 4 edges equal.
  have hS0 : ∑ q ∈ S0, term q = (1 / (2 * (B : ℝ))) *
      ((∑ j : Fin m, w j ^ 4) ^ 2 - ∑ j : Fin m, w j ^ 8) := by
    have hbij : ∑ q ∈ S0, term q = ∑ e ∈ P, (1 / (B : ℝ)) * (w e.1 ^ 4 * w e.2 ^ 4) := by
      refine Finset.sum_bij (fun q _ => q.1.1) ?_ ?_ ?_ ?_
      · intro q hq; simp only [S0, Q, Finset.mem_filter, Finset.mem_product] at hq; exact hq.1.1.1
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [S0, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only at hq₁ hq₂ heq
        obtain ⟨_, rfl, rfl, rfl⟩ := hq₁; obtain ⟨_, rfl, rfl, rfl⟩ := hq₂; subst heq; rfl
      · intro e he; exact ⟨((e, e), (e, e)), by simp [S0, Q, he], rfl⟩
      · intro q hq
        simp only [S0, Q, Finset.mem_filter, Finset.mem_product] at hq
        obtain ⟨⟨⟨he, _⟩, _⟩, h12, h23, h34⟩ := hq
        have heq1 : q.1.2 = q.1.1 := h12.symm
        have heq2 : q.2.1 = q.1.1 := (h12.trans h23).symm
        have heq3 : q.2.2 = q.1.1 := (h12.trans (h23.trans h34)).symm
        simp only [term, quadWof, quadEof, heq1, heq2, heq3]
        have hev : ∀ v : Fin m, Even (edgeDeg ![q.1.1, q.1.1, q.1.1, q.1.1] v) := fun v => by
          rw [edgeDeg_four]; exact ⟨2 * pairDeg q.1.1 v, by omega⟩
        rw [if_pos hev, mul_one]
        have hh : (fun ω => ∏ t : Fin 4, hashInd h (![q.1.1, q.1.1, q.1.1, q.1.1] t) ω) =
            fun ω => hashInd h q.1.1 ω := by
          funext ω
          simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, hashInd]
          split_ifs <;> norm_num
        rw [hh, hB.integral_hashInd hBpos (mem_upperPairs.mp he).ne]; ring
    rw [hbij, ← Finset.mul_sum]
    have h2 := two_mul_sum_upperPairs (fun j => w j ^ 4)
    have hpow8 : (∑ j : Fin m, (w j ^ 4) ^ 2) = ∑ j : Fin m, w j ^ 8 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hpow8] at h2
    have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
    have hsum_eq : ∑ e ∈ P, w e.1 ^ 4 * w e.2 ^ 4 =
        ((∑ j : Fin m, w j ^ 4) ^ 2 - ∑ j : Fin m, w j ^ 8) / 2 := by linarith [h2]
    rw [hsum_eq]; field_simp [hBne]
  -- (B) `S1, S2, S3`: two distinct pairs of equal edges.
  have hpair_sum_le : ∀ (S : Finset (QuadEdge m)) (proj : QuadEdge m → (Fin m × Fin m) × (Fin m × Fin m)),
      Set.InjOn proj S →
      (∀ q ∈ S, (proj q).1 ∈ P ∧ (proj q).2 ∈ P ∧ (proj q).1 ≠ (proj q).2 ∧
        term q = (1 / (B : ℝ) ^ 2) * (w (proj q).1.1 ^ 2 * w (proj q).1.2 ^ 2 *
          (w (proj q).2.1 ^ 2 * w (proj q).2.2 ^ 2))) →
      ∑ q ∈ S, term q ≤ (1 / (4 * (B : ℝ) ^ 2)) *
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    intro S proj hinj hproj
    have h1 : ∑ q ∈ S, term q =
        ∑ p ∈ S.image proj, (1 / (B : ℝ) ^ 2) *
          (w p.1.1 ^ 2 * w p.1.2 ^ 2 * (w p.2.1 ^ 2 * w p.2.2 ^ 2)) := by
      rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      exact Finset.sum_congr rfl fun q hq => (hproj q hq).2.2.2
    have hsub : S.image proj ⊆ P ×ˢ P := by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr ⟨(hproj q hq).1, (hproj q hq).2.1⟩
    rw [h1]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : (Fin m × Fin m) × (Fin m × Fin m) =>
        (1 / (B : ℝ) ^ 2) * (w p.1.1 ^ 2 * w p.1.2 ^ 2 * (w p.2.1 ^ 2 * w p.2.2 ^ 2)))
      fun _ _ _ => by positivity
    have htot : ∑ p ∈ P ×ˢ P, (1 / (B : ℝ) ^ 2) *
          (w p.1.1 ^ 2 * w p.1.2 ^ 2 * (w p.2.1 ^ 2 * w p.2.2 ^ 2)) =
        (1 / (4 * (B : ℝ) ^ 2)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_product]
      dsimp only
      rw [← Finset.sum_mul_sum, ← sq]
      have h2 := two_mul_sum_upperPairs (fun j => w j ^ 2)
      have hpow4 : (∑ j : Fin m, (w j ^ 2) ^ 2) = ∑ j : Fin m, w j ^ 4 :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hpow4] at h2
      have hsum_eq : ∑ e ∈ P, w e.1 ^ 2 * w e.2 ^ 2 =
          ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) / 2 := by linarith [h2]
      rw [hsum_eq]; ring
    exact hle.trans_eq htot
  have heval_pair : ∀ e f : Fin m × Fin m, e ∈ P → f ∈ P → e ≠ f →
      ∀ q : QuadEdge m,
        ((q.1.1 = e ∧ q.1.2 = e ∧ q.2.1 = f ∧ q.2.2 = f) ∨
         (q.1.1 = e ∧ q.1.2 = f ∧ q.2.1 = e ∧ q.2.2 = f) ∨
         (q.1.1 = e ∧ q.1.2 = f ∧ q.2.1 = f ∧ q.2.2 = e)) →
        term q = (1 / (B : ℝ) ^ 2) * (w e.1 ^ 2 * w e.2 ^ 2 * (w f.1 ^ 2 * w f.2 ^ 2)) := by
    intro e f he hf hne q hq
    have hev : ∀ v : Fin m, Even (edgeDeg (quadEof q) v) := fun v => by
      rw [quadEof, edgeDeg_four]
      rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rw [h1, h2, h3, h4] <;> exact ⟨pairDeg e v + pairDeg f v, by omega⟩
    have hh : (fun ω => ∏ t : Fin 4, hashInd h (quadEof q t) ω) =
        fun ω => hashInd h e ω * hashInd h f ω := by
      funext ω
      simp only [quadEof, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
        rw [h1, h2, h3, h4] <;> simp only [hashInd] <;> split_ifs <;> norm_num
    simp only [term, if_pos hev, mul_one, hh, hB.integral_hashInd_mul_of_ne hBpos he hf hne, quadWof]
    rcases hq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
      rw [h1, h2, h3, h4] <;> ring
  have hS1 : ∑ q ∈ S1, term q ≤ (1 / (4 * (B : ℝ) ^ 2)) *
      ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    refine hpair_sum_le S1 (fun q => (q.1.1, q.2.1))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, S1, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at hq₁ hq₂ h
        obtain ⟨_, rfl, rfl, _⟩ := hq₁; obtain ⟨_, rfl, rfl, _⟩ := hq₂
        obtain ⟨rfl, rfl⟩ := h; rfl)
      (fun q hq => by
        simp only [S1, Q, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨hq.1.1.1, hq.1.2.1, hq.2.2.2,
          heval_pair q.1.1 q.2.1 hq.1.1.1 hq.1.2.1 hq.2.2.2 q
            (Or.inl ⟨rfl, hq.2.1.symm, rfl, hq.2.2.1.symm⟩)⟩)
  have hS2 : ∑ q ∈ S2, term q ≤ (1 / (4 * (B : ℝ) ^ 2)) *
      ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    refine hpair_sum_le S2 (fun q => (q.1.1, q.1.2))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, S2, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at hq₁ hq₂ h
        obtain ⟨_, rfl, rfl, _⟩ := hq₁; obtain ⟨_, rfl, rfl, _⟩ := hq₂
        obtain ⟨rfl, rfl⟩ := h; rfl)
      (fun q hq => by
        simp only [S2, Q, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨hq.1.1.1, hq.1.1.2, hq.2.2.2,
          heval_pair q.1.1 q.1.2 hq.1.1.1 hq.1.1.2 hq.2.2.2 q
            (Or.inr (Or.inl ⟨rfl, rfl, hq.2.1.symm, hq.2.2.1.symm⟩))⟩)
  have hS3 : ∑ q ∈ S3, term q ≤ (1 / (4 * (B : ℝ) ^ 2)) *
      ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    refine hpair_sum_le S3 (fun q => (q.1.1, q.1.2))
      (fun q₁ hq₁ q₂ hq₂ h => by
        simp only [Finset.mem_coe, S3, Finset.mem_filter] at hq₁ hq₂
        rcases q₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases q₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only [Prod.mk.injEq] at hq₁ hq₂ h
        obtain ⟨_, rfl, rfl, _⟩ := hq₁; obtain ⟨_, rfl, rfl, _⟩ := hq₂
        obtain ⟨rfl, rfl⟩ := h; rfl)
      (fun q hq => by
        simp only [S3, Q, Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨hq.1.1.1, hq.1.1.2, hq.2.2.2,
          heval_pair q.1.1 q.1.2 hq.1.1.1 hq.1.1.2 hq.2.2.2 q
            (Or.inr (Or.inr ⟨rfl, rfl, hq.2.2.1.symm, hq.2.1.symm⟩))⟩)
  -- (C) `S4`: 4-cycles (dispatched to `sum_four_cycles_le`).
  have hS4 : ∑ q ∈ S4, term q ≤ (3 / (B : ℝ) ^ 3) *
      ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    have heq4 : ∑ q ∈ S4, term q =
        ∑ q ∈ S4, quadWof w q * (∫ ω, (∏ t : Fin 4, hashInd h (quadEof q t) ω) ∂μ) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [S4, Finset.mem_filter] at hq
      simp only [term, if_pos hq.2.1, mul_one]
    rw [heq4]
    exact sum_four_cycles_le hBpos hB w
  -- Combine `16 * (S0 + S1 + S2 + S3 + S4)`!
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hBpos.ne'
  have hcomb :
      16 * ((1 / (2 * (B : ℝ))) * ((∑ j : Fin m, w j ^ 4) ^ 2 - ∑ j : Fin m, w j ^ 8) +
        (1 / (4 * (B : ℝ) ^ 2)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 +
        (1 / (4 * (B : ℝ) ^ 2)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 +
        (1 / (4 * (B : ℝ) ^ 2)) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 +
        (3 / (B : ℝ) ^ 3) * ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2) =
      (8 / (B : ℝ)) * ((∑ j : Fin m, w j ^ 4) ^ 2 - ∑ j : Fin m, w j ^ 8) +
      (12 / (B : ℝ) ^ 2 + 48 / (B : ℝ) ^ 3) *
        ((∑ j : Fin m, w j ^ 2) ^ 2 - ∑ j : Fin m, w j ^ 4) ^ 2 := by
    field_simp [hBne]; ring
  linarith [hS0, hS1, hS2, hS3, hS4, hcomb]

/-! ### 8. Sharp simplex bound `S₄² - S₈ ≤ S₄ (1 - S₄) / 2 ≤ 1 / 8` -/

/-- On the probability simplex (`p j ≥ 0`, `∑ p j = 1`),
`S₄² - S₈ ≤ S₄ (1 - S₄) / 2` (exact at `(1/2, 1/2)` and `(1, 0, ...)`!). -/
theorem simplex_S4_sq_sub_S8_le_half_mul {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1) :
    (∑ j : Fin m, p j ^ 2) ^ 2 - ∑ j : Fin m, p j ^ 4 ≤
      (∑ j : Fin m, p j ^ 2) * (1 - ∑ j : Fin m, p j ^ 2) / 2 := by
  have hS4_sq_le_S6 : (∑ j : Fin m, p j ^ 2) ^ 2 ≤ ∑ j : Fin m, p j ^ 3 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j => Real.sqrt (p j)) (fun j => p j * Real.sqrt (p j))
    have hL : ∑ j : Fin m, Real.sqrt (p j) * (p j * Real.sqrt (p j)) = ∑ j : Fin m, p j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt (hp j)
      calc Real.sqrt (p j) * (p j * Real.sqrt (p j))
          = p j * (Real.sqrt (p j) * Real.sqrt (p j)) := by ring
        _ = p j ^ 2 := by rw [hsq, sq]
    have hR1 : ∑ j : Fin m, Real.sqrt (p j) ^ 2 = 1 := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hp j)
    have hR2 : ∑ j : Fin m, (p j * Real.sqrt (p j)) ^ 2 = ∑ j : Fin m, p j ^ 3 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hp j)]; ring
    rw [hL, hR1, hR2, one_mul] at hcs
    exact hcs
  have hpair : ∀ e ∈ upperPairs m,
      4 * (p e.1 ^ 2 * p e.2 ^ 2) ≤ p e.1 ^ 2 * p e.2 + p e.1 * p e.2 ^ 2 := by
    intro e he
    have hne : e.1 ≠ e.2 := (mem_upperPairs.mp he).ne
    have hle1 : p e.1 + p e.2 ≤ 1 := by
      rw [← hsum]
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({e.1, e.2} : Finset (Fin m))) fun j _ _ => hp j
      rwa [Finset.sum_pair hne] at hle
    have ha := hp e.1; have hb := hp e.2
    have h1 : 4 * (p e.1 * p e.2) ≤ (p e.1 + p e.2) ^ 2 := by nlinarith [sq_nonneg (p e.1 - p e.2)]
    have h2 : (p e.1 + p e.2) ^ 2 ≤ p e.1 + p e.2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg ha hb)
    linarith
  have hsum_pair : 4 * ∑ e ∈ upperPairs m, p e.1 ^ 2 * p e.2 ^ 2 ≤
      ∑ e ∈ upperPairs m, (p e.1 ^ 2 * p e.2 + p e.1 * p e.2 ^ 2) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hpair
  have hLHS : 4 * ∑ e ∈ upperPairs m, p e.1 ^ 2 * p e.2 ^ 2 =
      2 * ((∑ j : Fin m, p j ^ 2) ^ 2 - ∑ j : Fin m, p j ^ 4) := by
    have h2 := two_mul_sum_upperPairs (fun j => p j ^ 2)
    have hpow4 : (∑ j : Fin m, (p j ^ 2) ^ 2) = ∑ j : Fin m, p j ^ 4 :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hpow4] at h2; linarith
  have hRHS : ∑ e ∈ upperPairs m, (p e.1 ^ 2 * p e.2 + p e.1 * p e.2 ^ 2) =
      (∑ j : Fin m, p j ^ 2) - ∑ j : Fin m, p j ^ 3 := by
    have hprod : (∑ i : Fin m, p i ^ 2) * (∑ j : Fin m, p j) =
        ∑ i : Fin m, ∑ j : Fin m, p i ^ 2 * p j := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
    rw [hsum, mul_one] at hprod
    rw [hprod, sum_double_split (fun q => p q.1 ^ 2 * p q.2)]
    have hdiag : ∑ i : Fin m, p i ^ 2 * p i = ∑ j : Fin m, p j ^ 3 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hlow : ∑ e ∈ upperPairs m, p e.2 ^ 2 * p e.1 = ∑ e ∈ upperPairs m, p e.1 * p e.2 ^ 2 :=
      Finset.sum_congr rfl fun e _ => by ring
    rw [hdiag, hlow, Finset.sum_add_distrib]; ring
  linarith [hsum_pair, hLHS, hRHS, hS4_sq_le_S6]

/-- Corollary: `S₄² - S₈ ≤ 1 / 8` on the probability simplex (exact at `(1/2, 1/2)`). -/
theorem simplex_S4_sq_sub_S8_le_eighth {m : ℕ} {p : Fin m → ℝ}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : Fin m, p j = 1) :
    (∑ j : Fin m, p j ^ 2) ^ 2 - ∑ j : Fin m, p j ^ 4 ≤ 1 / 8 := by
  have h1 := simplex_S4_sq_sub_S8_le_half_mul hp hsum
  nlinarith [sq_nonneg ((∑ j : Fin m, p j ^ 2) - 1 / 2)]

end Talon.KaneNelson
