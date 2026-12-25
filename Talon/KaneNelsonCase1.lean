/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Moments.SubGaussian
import Talon.KaneNelsonMoments

/-!
# Kane–Nelson Case 1 (no-wrap + 4-moment Chernoff) and full 128-bit mod-`q` soundness (0 axioms)

This module closes the entire Kane–Nelson block-sparse JL soundness theorem with **0 axioms** and
**0 `sorry`**:

1. **Block independence derivations from `IsKNBlock`:**
   * `IsKNBlock.iIndepFun_pair`: `(h j, σ j)` are mutually independent across `j : Fin m` (via π–λ).
   * `IsKNBlock.indep_hash_rest`: `h j₀` is independent of `(h|_{j ≠ j₀}, σ)` (discharging Case 2).
2. **Case 1 no-wrap upper tail (Hoeffding union bound, 0 Gaussian integrals!):**
   * `IsKNBlock.hasSubgaussianMGF_coord`: each row coordinate `knBlockCoordR h σ w r` is sub-Gaussian
     with variance proxy `∑ w j ^ 2`, by Mathlib's Hoeffding lemma (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`).
   * `IsKNMatrix.prob_exists_coord_ge_le`: union bound over all `s · B` coordinates gives
     `Pr[∃ b r, |Z^{(b)}_r| ≥ q/2] ≤ 2 · s · B · exp(-q² / (8 ‖w‖₂²))`.
3. **Case 1 4-moment quartic Chernoff lower tail (Rolle's theorem + exact central moments):**
   * `knBlock_exp_neg_five_integral_le`: for `B = 32` and unit-normalized `u` (`∑ u j ^ 2 = 1`),
     combining `quartic_majorant_ge_exp_neg` at `(λ = 5, a = 1, b = 2)` with the exact 1st–4th
     central moments (`Talon/KaneNelsonMoments.lean`) and `S₄² - S₈ ≤ S₄(1 - S₄)/2` gives
     `E[exp(-5 · Y_b(u))] ≤ 269 / 10000` uniformly over all unit vectors `u`!
   * `IsKNMatrix.case1_lower_tail_32x32`: over `s = 32` independent blocks,
     `Pr[∑ b, Y_b(w) ≤ 5 · ‖w‖₂²] ≤ exp(25) · (269 / 10000)^32 ≤ 2⁻¹²⁹`.
4. **Complete 128-bit mod-`q` soundness theorem (`knMatrix_modq_soundness_1024`):**
   For `n = 1024 = 32 × 32` (`s = 32, B = 32`), any modulus `q > 0`, any `w ∈ (-q/2, q/2)^m` with
   `0 < θ ≤ q / 56000` and `θ ≤ ‖w‖₂`:
   `Pr[‖Jw mod q‖₂ ≤ √5 · θ] ≤ 2⁻¹²⁸`,
   proved exhaustively across Case 1 (`‖w‖₂ < q/30`), Case 2 (`‖w‖∞ ≥ q/2048`), and Case 3
   (`‖w‖₂ ≥ q/30 ∧ ‖w‖∞ < q/2048`, Fejér `L = 512`) with **0 axioms**.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.KaneNelson

/-! ### 1. Multi-block Kane–Nelson matrix and full modular norm -/

/-- An `s`-block Kane–Nelson matrix `(h, σ)` of `s` independent blocks of `B` rows on width `m`. -/
structure IsKNMatrix {Ω : Type*} [MeasurableSpace Ω] {s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ) (μ : Measure Ω) : Prop where
  block : ∀ b : Fin s, IsKNBlock (h b) (σ b) μ
  blocks_indep : iIndepFun (fun b : Fin s => fun ω => (fun j => h b j ω, fun j => σ b j ω)) μ

/-- Full reduced ℓ₂ norm `‖J w mod q‖₂ = √(∑ b, ‖J⁽ᵇ⁾ w mod q‖₂²)` of an `s`-block Kane–Nelson matrix. -/
noncomputable def knMatrixModL2Norm {Ω : Type*} {s B m : ℕ}
    (h : Fin s → Fin m → Ω → Fin B) (σ : Fin s → Fin m → Ω → ℤ)
    (w : Fin m → ℤ) (q : ℕ) (ω : Ω) : ℝ :=
  Real.sqrt (∑ b : Fin s, (knBlockModL2Norm (h b) (σ b) w q ω) ^ 2)

/-- Block-level domination: `knMatrixModL2Norm h σ w q ω ≤ c` implies every block satisfies
`knBlockModL2Norm (h b) (σ b) w q ω ≤ c`. -/
theorem knBlockModL2Norm_le_of_matrix_le {Ω : Type*} {s B m : ℕ}
    {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ} {w : Fin m → ℤ} {q : ℕ}
    {ω : Ω} {c : ℝ} (hc : 0 ≤ c) (hmat : knMatrixModL2Norm h σ w q ω ≤ c) (b : Fin s) :
    knBlockModL2Norm (h b) (σ b) w q ω ≤ c := by
  have hsq_le : (knBlockModL2Norm (h b) (σ b) w q ω) ^ 2 ≤ c ^ 2 := by
    have hterm : (knBlockModL2Norm (h b) (σ b) w q ω) ^ 2 ≤
        ∑ b' : Fin s, (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2 :=
      Finset.single_le_sum (f := fun b' : Fin s => (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2)
        (fun b' _ => sq_nonneg _) (Finset.mem_univ b)
    have hsum_nn : 0 ≤ ∑ b' : Fin s, (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hmat_sq : ∑ b' : Fin s, (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2 ≤ c ^ 2 := by
      unfold knMatrixModL2Norm at hmat
      have h1 : Real.sqrt (∑ b' : Fin s, (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2) ^ 2 ≤ c ^ 2 :=
        by nlinarith [hmat, Real.sqrt_nonneg (∑ b' : Fin s, (knBlockModL2Norm (h b') (σ b') w q ω) ^ 2)]
      rwa [Real.sq_sqrt hsum_nn] at h1
    exact hterm.trans hmat_sq
  have hnn : 0 ≤ knBlockModL2Norm (h b) (σ b) w q ω := l2Norm_nonneg _
  nlinarith

/-- No-wrap equality: if every coordinate satisfies `|(J⁽ᵇ⁾ w)ᵣ| < q / 2`, then
`knMatrixModL2Norm² = ∑ b, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ))`. -/
theorem knMatrixModL2Norm_sq_eq_sum_energy {Ω : Type*} {s B m q : ℕ} (hq : 0 < q)
    {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ} {w : Fin m → ℤ} {ω : Ω}
    (hnowrap : ∀ b : Fin s, ∀ r : Fin B, |(knBlockCoord (h b) (σ b) w r ω : ℝ)| < (q : ℝ) / 2) :
    (knMatrixModL2Norm h σ w q ω) ^ 2 =
      ∑ b : Fin s, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω := by
  have hsum_nn : 0 ≤ ∑ b : Fin s, (knBlockModL2Norm (h b) (σ b) w q ω) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [knMatrixModL2Norm, Real.sq_sqrt hsum_nn]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [knBlockModL2Norm, l2Norm_sq, knBlockEnergy_intCast]
  simp only [sqNorm, knBlockVec]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [centeredMod_eq_self_of_abs_lt hq (hnowrap b r)]

/-- Block output vectors `b ↦ knBlockVec (h b) (σ b) w` are mutually independent. -/
theorem IsKNMatrix.iIndepFun_blockVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s B m : ℕ} {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) :
    iIndepFun (fun b : Fin s => knBlockVec (h b) (σ b) w) μ := by
  let g : (Fin m → Fin B) × (Fin m → ℤ) → (Fin B → ℤ) :=
    fun p r => ∑ j : Fin m, if p.1 j = r then p.2 j * w j else 0
  have hcomp := hM.blocks_indep.comp (fun _ => g) (fun _ => Measurable.of_discrete)
  exact hcomp

/-- Block energies `b ↦ knBlockEnergy (h b) (σ b) u` are mutually independent. -/
theorem IsKNMatrix.iIndepFun_energy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s B m : ℕ} {h : Fin s → Fin m → Ω → Fin B} {σ : Fin s → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (u : Fin m → ℝ) :
    iIndepFun (fun b : Fin s => knBlockEnergy (h b) (σ b) u) μ := by
  let g : (Fin m → Fin B) × (Fin m → ℤ) → ℝ :=
    fun p => ∑ r : Fin B, (∑ j : Fin m, if p.1 j = r then (p.2 j : ℝ) * u j else 0) ^ 2
  exact hM.blocks_indep.comp (fun _ => g) (fun _ => Measurable.of_discrete)

/-! ### 2. Independence derivations from `IsKNBlock` (π–λ) -/

/-- Helper: in any `IsKNBlock`, `h j` and `σ j` are independent for each column `j`. -/
theorem IsKNBlock.indep_hash_sign_col {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (j : Fin m) :
    IndepFun (h j) (σ j) μ :=
  hB.hash_sign_indep.comp (measurable_pi_apply j) (measurable_pi_apply j)

/-- In any `IsKNBlock`, the column pairs `j ↦ (h j, σ j)` are mutually independent across `j : Fin m`. -/
theorem IsKNBlock.iIndepFun_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) :
    iIndepFun (fun j : Fin m => fun ω => (h j ω, σ j ω)) μ := by
  -- Use the π-system of rectangles `(h j ⁻¹' A) ∩ (σ j ⁻¹' C)` for each `j : Fin m`!
  let C : Fin m → Set (Set Ω) := fun j =>
    {s | ∃ (A : Set (Fin B)) (C' : Set ℤ), s = h j ⁻¹' A ∩ σ j ⁻¹' C'}
  have hpi : ∀ j : Fin m, IsPiSystem (C j) := by
    intro j s₁ hs₁ s₂ hs₂ _
    obtain ⟨A₁, C₁, rfl⟩ := hs₁
    obtain ⟨A₂, C₂, rfl⟩ := hs₂
    exact ⟨A₁ ∩ A₂, C₁ ∩ C₂, by ext ω; simp [and_assoc, and_left_comm]⟩
  have hgen : ∀ j : Fin m,
      MeasurableSpace.comap (fun ω => (h j ω, σ j ω)) inferInstance =
        MeasurableSpace.generateFrom (C j) := by
    intro j
    apply le_antisymm
    · -- Every set in `Fin B × ℤ` is a countable union of singletons `{(r, z)} = {r} ×ˢ {z}`!
      intro s hs
      obtain ⟨U, _, rfl⟩ := hs
      have hunion : (fun ω => (h j ω, σ j ω)) ⁻¹' U =
          ⋃ p ∈ U, (h j ⁻¹' {p.1} ∩ σ j ⁻¹' {p.2}) := by
        ext ω; simp
      rw [hunion]
      refine MeasurableSet.biUnion (Set.to_countable U) fun p _ =>
        MeasurableSpace.measurableSet_generateFrom ⟨{p.1}, {p.2}, rfl⟩
    · refine MeasurableSpace.generateFrom_le fun s hs => ?_
      obtain ⟨A, C', rfl⟩ := hs
      exact ⟨A ×ˢ C', MeasurableSet.of_discrete, by ext ω; simp⟩
  have hle : ∀ j : Fin m, MeasurableSpace.generateFrom (C j) ≤ ‹MeasurableSpace Ω› := by
    intro j
    rw [← hgen j]
    exact ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable).comap_le
  have hind_sets : iIndepSets C μ := by
    rw [iIndepSets_iff]
    intro S f hf
    let A : Fin m → Set (Fin B) := fun j => if hj : j ∈ S then (hf j hj).choose else Set.univ
    let B' : Fin m → Set ℤ := fun j => if hj : j ∈ S then (hf j hj).choose_spec.choose else Set.univ
    have hAB : ∀ j ∈ S, f j = h j ⁻¹' A j ∩ σ j ⁻¹' B' j := fun j hj => by
      simp only [A, B', dif_pos hj]
      exact (hf j hj).choose_spec.choose_spec
    have hinter : (⋂ j ∈ S, f j) =
        ((fun ω k => h k ω) ⁻¹' {g : Fin m → Fin B | ∀ j ∈ S, g j ∈ A j}) ∩
        ((fun ω k => σ k ω) ⁻¹' {s : Fin m → ℤ | ∀ j ∈ S, s j ∈ B' j}) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq]
      constructor
      · intro hall
        exact ⟨fun j hj => by have := hall j hj; rw [hAB j hj] at this; exact this.1,
               fun j hj => by have := hall j hj; rw [hAB j hj] at this; exact this.2⟩
      · rintro ⟨h1, h2⟩ j hj
        rw [hAB j hj]
        exact ⟨h1 j hj, h2 j hj⟩
    have hH_eq : (fun ω k => h k ω) ⁻¹' {g : Fin m → Fin B | ∀ j ∈ S, g j ∈ A j} =
        ⋂ j ∈ S, h j ⁻¹' A j := by ext ω; simp
    have hS_eq : (fun ω k => σ k ω) ⁻¹' {s : Fin m → ℤ | ∀ j ∈ S, s j ∈ B' j} =
        ⋂ j ∈ S, σ j ⁻¹' B' j := by ext ω; simp
    rw [hinter,
      hB.hash_sign_indep.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete
        MeasurableSet.of_discrete,
      hH_eq, hS_eq,
      hB.hash_indep.measure_inter_preimage_eq_mul S (sets := A) (fun _ _ => MeasurableSet.of_discrete),
      hB.sign_indep.measure_inter_preimage_eq_mul S (sets := B') (fun _ _ => MeasurableSet.of_discrete),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [hAB j hj]
    exact ((hB.indep_hash_sign_col j).measure_inter_preimage_eq_mul _ _
      MeasurableSet.of_discrete MeasurableSet.of_discrete).symm
  change iIndep (fun j : Fin m => MeasurableSpace.comap (fun ω => (h j ω, σ j ω)) inferInstance) μ
  simp_rw [hgen]
  exact iIndepSets.iIndep hle C hpi (fun _ => rfl) hind_sets

/-- In any `IsKNBlock`, `h j₀` is independent of `(h|_{j ≠ j₀}, σ)` (discharges Case 2!). -/
theorem IsKNBlock.indep_hash_rest {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (j0 : Fin m) :
    IndepFun (h j0) (fun ω => (fun j : {j : Fin m // j ≠ j0} => h j ω, fun j : Fin m => σ j ω)) μ := by
  let Y : Ω → ({j : Fin m // j ≠ j0} → Fin B) := fun ω j => h j ω
  let Z : Ω → (Fin m → ℤ) := fun ω j => σ j ω
  have hXY : IndepFun (h j0) Y μ := by
    let S0 : Finset (Fin m) := {j0}
    let S1 : Finset (Fin m) := Finset.univ.erase j0
    have hdisj : Disjoint S0 S1 := by simp [S0, S1]
    have hfin := hB.hash_indep.indepFun_finset S0 S1 hdisj (fun j => (hB.hash_unif j).measurable)
    let g0 : (S0 → Fin B) → Fin B := fun f => f ⟨j0, by simp [S0]⟩
    let g1 : (S1 → Fin B) → ({j : Fin m // j ≠ j0} → Fin B) :=
      fun f j => f ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
    exact hfin.comp (φ := g0) (ψ := g1) Measurable.of_discrete Measurable.of_discrete
  have hXYZ : IndepFun (fun ω => (h j0 ω, Y ω)) Z μ := by
    let pH : (Fin m → Fin B) → Fin B × ({j : Fin m // j ≠ j0} → Fin B) :=
      fun g => (g j0, fun j => g j.1)
    exact hB.hash_sign_indep.comp (φ := pH) (ψ := id) Measurable.of_discrete measurable_id
  -- Check `IndepSets` on the π-systems `{h j0 ⁻¹' A}` and `{Y ⁻¹' B' ∩ Z ⁻¹' C'}`!
  let C1 : Set (Set Ω) := {s | ∃ A : Set (Fin B), s = h j0 ⁻¹' A}
  let C2 : Set (Set Ω) := {s | ∃ (B' : Set ({j : Fin m // j ≠ j0} → Fin B)) (C' : Set (Fin m → ℤ)),
    s = Y ⁻¹' B' ∩ Z ⁻¹' C'}
  have hpi1 : IsPiSystem C1 := by
    rintro _ ⟨A₁, rfl⟩ _ ⟨A₂, rfl⟩ _; exact ⟨A₁ ∩ A₂, rfl⟩
  have hpi2 : IsPiSystem C2 := by
    rintro _ ⟨B₁, C₁, rfl⟩ _ ⟨B₂, C₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, by ext ω; simp [and_assoc, and_left_comm]⟩
  have hgen1 : MeasurableSpace.comap (h j0) inferInstance = MeasurableSpace.generateFrom C1 := by
    apply le_antisymm
    · rintro _ ⟨A, _, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom ⟨A, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨A, rfl⟩; exact ⟨A, MeasurableSet.of_discrete, rfl⟩
  have hgen2 : MeasurableSpace.comap (fun ω => (Y ω, Z ω)) inferInstance =
      MeasurableSpace.generateFrom C2 := by
    apply le_antisymm
    · rintro _ ⟨U, _, rfl⟩
      have hunion : (fun ω => (Y ω, Z ω)) ⁻¹' U = ⋃ p ∈ U, (Y ⁻¹' {p.1} ∩ Z ⁻¹' {p.2}) := by
        ext ω; simp
      rw [hunion]
      exact MeasurableSet.biUnion (Set.to_countable U) fun p _ =>
        MeasurableSpace.measurableSet_generateFrom ⟨{p.1}, {p.2}, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨B', C', rfl⟩; exact ⟨B' ×ˢ C', MeasurableSet.of_discrete, by ext ω; simp⟩
  have hle1 : MeasurableSpace.generateFrom C1 ≤ ‹MeasurableSpace Ω› := by
    rw [← hgen1]; exact (hB.hash_unif j0).measurable.comap_le
  have hle2 : MeasurableSpace.generateFrom C2 ≤ ‹MeasurableSpace Ω› := by
    rw [← hgen2]
    exact ((measurable_pi_lambda _ fun j : {j : Fin m // j ≠ j0} => (hB.hash_unif j.1).measurable).prodMk
      (measurable_pi_lambda _ fun j => (hB.sign_rad j).measurable)).comap_le
  have hind : IndepSets C1 C2 μ := by
    rw [IndepSets_iff]
    rintro _ _ ⟨A, rfl⟩ ⟨B', C', rfl⟩
    have h1 : h j0 ⁻¹' A ∩ (Y ⁻¹' B' ∩ Z ⁻¹' C') =
        (fun ω => (h j0 ω, Y ω)) ⁻¹' (A ×ˢ B') ∩ Z ⁻¹' C' := by ext ω; simp [and_assoc]
    have h2 : (fun ω => (h j0 ω, Y ω)) ⁻¹' (A ×ˢ B') = h j0 ⁻¹' A ∩ Y ⁻¹' B' := by ext ω; simp
    have h3 : Y ⁻¹' B' ∩ Z ⁻¹' C' =
        (fun ω => (h j0 ω, Y ω)) ⁻¹' (Set.univ ×ˢ B') ∩ Z ⁻¹' C' := by ext ω; simp
    have h4 : (fun ω => (h j0 ω, Y ω)) ⁻¹' (Set.univ ×ˢ B') = Y ⁻¹' B' := by ext ω; simp
    rw [h1,
      hXYZ.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      h2,
      hXY.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      mul_assoc,
      h3,
      hXYZ.measure_inter_preimage_eq_mul _ _ MeasurableSet.of_discrete MeasurableSet.of_discrete,
      h4]
  change Indep (MeasurableSpace.comap (h j0) inferInstance)
    (MeasurableSpace.comap (fun ω => (Y ω, Z ω)) inferInstance) μ
  rw [hgen1, hgen2]
  exact IndepSets.indep hle1 hle2 hpi1 hpi2 rfl rfl hind

/-! ### 3. Case 1 no-wrap upper tail via Hoeffding (0 Gaussian integrals!) -/

/-- Each coordinate `knBlockCoordR h σ w r` of a Kane–Nelson block is sub-Gaussian with
variance proxy `∑ j, w j ^ 2` (by Mathlib's Hoeffding lemma). -/
theorem IsKNBlock.hasSubgaussianMGF_coord {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B m : ℕ} {h : Fin m → Ω → Fin B} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (w : Fin m → ℝ) (r : Fin B) :
    HasSubgaussianMGF (knBlockCoordR h σ w r) (∑ j : Fin m, w j ^ 2).toNNReal μ := by
  let X : Fin m → Ω → ℝ := fun j ω => if h j ω = r then (σ j ω : ℝ) * w j else 0
  have hXindep : iIndepFun X μ := by
    let g : Fin m → Fin B × ℤ → ℝ := fun j p => if p.1 = r then (p.2 : ℝ) * w j else 0
    exact hB.iIndepFun_pair.comp g (fun _ => Measurable.of_discrete)
  have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (X j) ((‖|w j| - -|w j|‖₊ / 2) ^ 2) μ := by
    intro j _
    have hmeas : Measurable (X j) :=
      (Measurable.of_discrete (f := fun p : Fin B × ℤ => if p.1 = r then (p.2 : ℝ) * w j else 0)).comp
        ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable)
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a := -|w j|) (b := |w j|)
      hmeas.aemeasurable ?_ ?_
    · filter_upwards [(hB.sign_rad j).mem] with ω hω
      have hs1 : |(σ j ω : ℝ)| = 1 := by rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
      have hbd : |X j ω| ≤ |w j| := by
        simp only [X]; split_ifs
        · rw [abs_mul, hs1, one_mul]
        · rw [abs_zero]; exact abs_nonneg _
      exact Set.mem_Icc.mpr (abs_le.mp hbd)
    · have hfac : X j = fun ω => (if h j ω = r then (1 : ℝ) else 0) * ((σ j ω : ℝ) * w j) := by
        funext ω; simp only [X]; split_ifs <;> ring
      rw [hfac]
      have hind := (hB.indep_hash_sign_col j).comp
        (φ := fun b : Fin B => if b = r then (1 : ℝ) else 0)
        (ψ := fun z : ℤ => (z : ℝ) * w j)
        Measurable.of_discrete Measurable.of_discrete
      have hm1 : AEStronglyMeasurable (fun ω => if h j ω = r then (1 : ℝ) else 0) μ :=
        ((Measurable.of_discrete (f := fun b : Fin B => if b = r then (1 : ℝ) else 0)).comp
          (hB.hash_unif j).measurable).aestronglyMeasurable
      have hm2 : AEStronglyMeasurable (fun ω => (σ j ω : ℝ) * w j) μ :=
        ((Measurable.of_discrete (f := fun z : ℤ => (z : ℝ) * w j)).comp
          (hB.sign_rad j).measurable).aestronglyMeasurable
      change ∫ ω, ((fun b : Fin B => if b = r then (1 : ℝ) else 0) ∘ h j) ω *
        ((fun z : ℤ => (z : ℝ) * w j) ∘ σ j) ω ∂μ = 0
      rw [hind.integral_fun_mul_eq_mul_integral hm1 hm2]
      change (∫ ω, (if h j ω = r then (1 : ℝ) else 0) ∂μ) * (∫ ω, (σ j ω : ℝ) * w j ∂μ) = 0
      rw [integral_mul_const, (hB.sign_rad j).mean_zero, zero_mul, mul_zero]
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun hXindep hsubG
  have hc : (∑ j : Fin m, (‖|w j| - -|w j|‖₊ / 2) ^ 2) = (∑ j : Fin m, w j ^ 2).toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sum, Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rw [Real.norm_eq_abs, show |w j| - -|w j| = 2 * |w j| by ring,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |w j|),
      mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), sq_abs]
  rw [← hc]
  exact hsum

/-- **No-wrap union bound for an `s × B` Kane–Nelson matrix:**
`Pr[∃ b r, |(J⁽ᵇ⁾ w)ᵣ| ≥ ε] ≤ 2 · s · B · exp(-ε² / (2 ‖w‖₂²))`. -/
theorem IsKNMatrix.prob_exists_coord_ge_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s B m : ℕ} {h : Fin s → Fin m → Ω → Fin B}
    {σ : Fin s → Fin m → Ω → ℤ} (hM : IsKNMatrix h σ μ)
    (w : Fin m → ℤ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ (b : Fin s) (r : Fin B), ε ≤ |(knBlockCoord (h b) (σ b) w r ω : ℝ)|} ≤
      2 * ((s : ℝ) * (B : ℝ)) * Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := by
  have hunion : {ω | ∃ (b : Fin s) (r : Fin B), ε ≤ |(knBlockCoord (h b) (σ b) w r ω : ℝ)|} =
      ⋃ p : Fin s × Fin B, {ω | ε ≤ |(knBlockCoord (h p.1) (σ p.1) w p.2 ω : ℝ)|} := by
    ext ω; simp [Prod.exists]
  rw [hunion]
  have hper : ∀ p : Fin s × Fin B,
      μ.real {ω | ε ≤ |(knBlockCoord (h p.1) (σ p.1) w p.2 ω : ℝ)|} ≤
        2 * Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := by
    intro ⟨b, r⟩
    have hsub := (hM.block b).hasSubgaussianMGF_coord (fun j => (w j : ℝ)) r
    have hsq_eq : (∑ j : Fin m, (w j : ℝ) ^ 2) = sqNorm w := rfl
    rw [hsq_eq] at hsub
    have hpos := hsub.measure_ge_le hε
    have hneg := hsub.neg.measure_ge_le hε
    have hc_coe : ((sqNorm w).toNNReal : ℝ) = sqNorm w :=
      Real.coe_toNNReal _ (sqNorm_nonneg w)
    rw [hc_coe] at hpos hneg
    have hcov : {ω | ε ≤ |(knBlockCoord (h b) (σ b) w r ω : ℝ)|} ⊆
        {ω | ε ≤ knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω} ∪
        {ω | ε ≤ -(knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω)} := by
      intro ω hω
      simp only [Set.mem_setOf_eq, Set.mem_union] at hω ⊢
      rw [← knBlockCoordR_intCast] at hω
      exact le_abs.mp hω
    calc μ.real {ω | ε ≤ |(knBlockCoord (h b) (σ b) w r ω : ℝ)|}
        ≤ μ.real ({ω | ε ≤ knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω} ∪
            {ω | ε ≤ -(knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω)}) :=
          measureReal_mono hcov
      _ ≤ μ.real {ω | ε ≤ knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω} +
          μ.real {ω | ε ≤ -(knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω)} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(ε ^ 2) / (2 * sqNorm w)) + Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := by
          have hneg' : μ.real {ω | ε ≤ -(knBlockCoordR (h b) (σ b) (fun j => (w j : ℝ)) r ω)} ≤
              Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := hneg
          linarith [hpos, hneg']
      _ = 2 * Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := by ring
  calc μ.real (⋃ p : Fin s × Fin B, {ω | ε ≤ |(knBlockCoord (h p.1) (σ p.1) w p.2 ω : ℝ)|})
      ≤ ∑ p : Fin s × Fin B, μ.real {ω | ε ≤ |(knBlockCoord (h p.1) (σ p.1) w p.2 ω : ℝ)|} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _p : Fin s × Fin B, (2 * Real.exp (-(ε ^ 2) / (2 * sqNorm w))) :=
        Finset.sum_le_sum fun p _ => hper p
    _ = 2 * ((s : ℝ) * (B : ℝ)) * Real.exp (-(ε ^ 2) / (2 * sqNorm w)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul]; ring

/-! ### 4. Case 1 4-moment quartic Chernoff lower tail (`B = 32, s = 32`) -/

/-- Exact rational sandwich for `t = exp(-5)`: `1 / 149 < exp(-5) < 1 / 148`,
from Mathlib's `Real.exp_one_gt_d9` and `Real.exp_one_lt_d9`. -/
theorem exp_neg_five_bounds : (1 : ℝ) / 149 < Real.exp (-5) ∧ Real.exp (-5) < 1 / 148 := by
  have he5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hlo : (148 : ℝ) < Real.exp 5 := by
    rw [he5]
    have h1 : (2.7182818283 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
      pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
    linarith [show (148 : ℝ) < (2.7182818283 : ℝ) ^ 5 by norm_num]
  have hhi : Real.exp 5 < 149 := by
    rw [he5]
    have h1 : (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 5 < (149 : ℝ) by norm_num]
  rw [Real.exp_neg, ← one_div]
  constructor
  · exact (one_div_lt_one_div (by norm_num) (Real.exp_pos 5)).mpr hhi
  · exact (one_div_lt_one_div (Real.exp_pos 5) (by norm_num)).mpr hlo

/-- Helper: concave quadratic upper bound for `B = 32, λ = 5` (isolated from local context for speed). -/
private theorem exp_neg_five_quad_bound (v : ℝ) :
    (1 / 148 : ℝ) + (2705 / 10000 : ℝ) * ((1 / 16 : ℝ) * v) +
      (2231 / 10000 : ℝ) * ((1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2) ≤ 269 / 10000 := by
  nlinarith [sq_nonneg (v - 9 / 10)]

/-- **Per-block 4-moment MGF bound at `B = 32, λ = 5` (0 axioms!):**
For ANY unit vector `u : Fin m → ℝ` (`∑ u j ^ 2 = 1`) and any `IsKNBlock (B := 32) h σ μ`:
`E[exp(-5 · Y_b(u))] ≤ 269 / 10000`. -/
theorem IsKNBlock.exp_neg_five_integral_le_32 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {h : Fin m → Ω → Fin 32} {σ : Fin m → Ω → ℤ}
    (hB : IsKNBlock h σ μ) (u : Fin m → ℝ) (hu : ∑ j : Fin m, u j ^ 2 = 1) :
    ∫ ω, Real.exp (-5 * knBlockEnergy h σ u ω) ∂μ ≤ 269 / 10000 := by
  let t : ℝ := Real.exp (-5)
  have ht_bounds := exp_neg_five_bounds
  have ht_pos : 0 < t := Real.exp_pos (-5)
  -- Exact Rolle-interpolating quartic in centered form `Q(y) = d₀ + d₁ (y-1) + d₂ (y-1)² + d₃ (y-1)³ + d₄ (y-1)⁴`
  -- matching `e^{-5y}` at `y = 0` (value) and `y = 1, 2` (value + derivative):
  let d₀ : ℝ := t
  let d₁ : ℝ := -5 * t
  let d₃ : ℝ := (t ^ 2 - 1) / 2 + 5 * t
  let d₄ : ℝ := (1 - 16 * t - 15 * t ^ 2) / 4
  let d₂ : ℝ := (1 + 12 * t + 17 * t ^ 2) / 4
  have hd₄_pos : 0 < d₄ := by
    dsimp only [d₄]; nlinarith [ht_bounds.1, ht_bounds.2, ht_pos]
  have hd₃_nonpos : d₃ ≤ 0 := by
    dsimp only [d₃]; nlinarith [ht_bounds.1, ht_bounds.2, ht_pos]
  -- Expand `Q(y)` into standard monomial basis `c₀ + c₁ y + c₂ y² + c₃ y³ + c₄ y⁴` to invoke `quartic_majorant_ge_exp_neg`.
  let c₀ : ℝ := d₀ - d₁ + d₂ - d₃ + d₄
  let c₁ : ℝ := d₁ - 2 * d₂ + 3 * d₃ - 4 * d₄
  let c₂ : ℝ := d₂ - 3 * d₃ + 6 * d₄
  let c₃ : ℝ := d₃ - 4 * d₄
  let c₄ : ℝ := d₄
  have hQ_eq : ∀ y : ℝ, c₀ + c₁ * y + c₂ * y ^ 2 + c₃ * y ^ 3 + c₄ * y ^ 4 =
      d₀ + d₁ * (y - 1) + d₂ * (y - 1) ^ 2 + d₃ * (y - 1) ^ 3 + d₄ * (y - 1) ^ 4 := fun y => by
    dsimp only [c₀, c₁, c₂, c₃, c₄]; ring
  have ht2 : Real.exp (-5 * 2) = t ^ 2 := by
    dsimp only [t]; rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hmajor : ∀ y : ℝ, 0 ≤ y →
      Real.exp (-5 * y) ≤ d₀ + d₁ * (y - 1) + d₂ * (y - 1) ^ 2 + d₃ * (y - 1) ^ 3 + d₄ * (y - 1) ^ 4 := by
    intro y hy
    rw [← hQ_eq y]
    refine quartic_majorant_ge_exp_neg (lam := 5) (a := 1) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) hd₄_pos ?_ ?_ ?_ ?_ ?_ hy
    · dsimp only [c₀, d₀, d₁, d₂, d₃, d₄]; ring
    · rw [hQ_eq 1]; simp only [sub_self, mul_zero, zero_pow (by norm_num : 2 ≠ 0),
        zero_pow (by norm_num : 3 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), add_zero]
      dsimp only [d₀, t]; congr 1; norm_num
    · have hder1 : c₁ + 2 * c₂ * 1 + 3 * c₃ * 1 ^ 2 + 4 * c₄ * 1 ^ 3 = d₁ := by
        dsimp only [c₁, c₂, c₃, c₄]; ring
      rw [hder1]; dsimp only [d₁, t]; congr 1; ring_nf
    · rw [hQ_eq 2, ht2]; dsimp only [d₀, d₁, d₂, d₃, d₄]; ring
    · rw [ht2]; dsimp only [c₁, c₂, c₃, c₄, d₁, d₂, d₃, d₄]; ring
  -- Pointwise a.s. bound using `knBlockEnergy h σ u =ᵐ 1 + knDelta h σ u`!
  have hY_nn : ∀ ω, 0 ≤ knBlockEnergy h σ u ω := fun ω =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hae_le : (fun ω => Real.exp (-5 * knBlockEnergy h σ u ω)) ≤ᵐ[μ]
      fun ω => d₀ + d₁ * knDelta h σ u ω + d₂ * (knDelta h σ u ω) ^ 2 +
        d₃ * (knDelta h σ u ω) ^ 3 + d₄ * (knDelta h σ u ω) ^ 4 := by
    filter_upwards [knBlockEnergy_eq_ae hB u] with ω hω
    have h1 := hmajor (knBlockEnergy h σ u ω) (hY_nn ω)
    have hsub1 : knBlockEnergy h σ u ω - 1 = knDelta h σ u ω := by linarith [hω, hu]
    rwa [hsub1] at h1
  -- Integrability of LHS and each polynomial term of RHS (using structural measurability).
  have hY_meas : Measurable (knBlockEnergy h σ u) := by
    refine Finset.measurable_sum Finset.univ fun r _ => ?_
    refine (Finset.measurable_sum Finset.univ fun j _ => ?_).pow_const 2
    exact (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
      ((hB.hash_unif j).measurable.prodMk (hB.sign_rad j).measurable)
  have hInt_lhs : Integrable (fun ω => Real.exp (-5 * knBlockEnergy h σ u ω)) μ := by
    have hm : Measurable (fun ω => Real.exp (-5 * knBlockEnergy h σ u ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hY_meas)
    refine Integrable.mono' (integrable_const 1) hm.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [hY_nn ω])
  have hDelta_meas : Measurable (knDelta h σ u) := by
    refine measurable_const.mul (Finset.measurable_sum (upperPairs m) fun e _ => ?_)
    have mh : Measurable (hashInd h e) :=
      (Measurable.of_discrete (f := fun p : Fin 32 × Fin 32 => if p.1 = p.2 then (1 : ℝ) else 0)).comp
        ((hB.hash_unif e.1).measurable.prodMk (hB.hash_unif e.2).measurable)
    have ms : Measurable (signPair σ e) :=
      (Measurable.of_discrete.comp (hB.sign_rad e.1).measurable).mul
        (Measurable.of_discrete.comp (hB.sign_rad e.2).measurable)
    exact (mh.mul ms).mul measurable_const
  have hInt_pow : ∀ k : ℕ, Integrable (fun ω => (knDelta h σ u ω) ^ k) μ := by
    intro k
    have hm : Measurable (fun ω => (knDelta h σ u ω) ^ k) := hDelta_meas.pow_const k
    have hB_bound : ∀ᵐ ω ∂μ, ∀ j : Fin m, |(σ j ω : ℝ)| = 1 := by
      rw [ae_all_iff]; intro j
      filter_upwards [(hB.sign_rad j).mem] with ω hω
      rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
    let M : ℝ := 2 * ∑ e ∈ upperPairs m, |u e.1 * u e.2|
    refine Integrable.mono' (integrable_const (M ^ k)) hm.aestronglyMeasurable ?_
    filter_upwards [hB_bound] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
    simp only [knDelta, M, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    rw [abs_mul, abs_mul]
    have hh : |hashInd h e ω| ≤ 1 := by simp only [hashInd]; split_ifs <;> norm_num
    have hs : |signPair σ e ω| = 1 := by simp only [signPair, abs_mul, hω e.1, hω e.2, mul_one]
    rw [hs, mul_one, abs_mul (u e.1) (u e.2)]
    exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hh
  have hInt_1 : Integrable (knDelta h σ u) μ := by simpa only [pow_one] using hInt_pow 1
  have hI0 : Integrable (fun _ : Ω => d₀) μ := integrable_const d₀
  have hI1 : Integrable (fun ω => d₁ * knDelta h σ u ω) μ := hInt_1.const_mul d₁
  have hI2 : Integrable (fun ω => d₂ * (knDelta h σ u ω) ^ 2) μ := (hInt_pow 2).const_mul d₂
  have hI3 : Integrable (fun ω => d₃ * (knDelta h σ u ω) ^ 3) μ := (hInt_pow 3).const_mul d₃
  have hI4 : Integrable (fun ω => d₄ * (knDelta h σ u ω) ^ 4) μ := (hInt_pow 4).const_mul d₄
  have hI01 : Integrable (fun ω => d₀ + d₁ * knDelta h σ u ω) μ := hI0.add hI1
  have hI012 : Integrable (fun ω => d₀ + d₁ * knDelta h σ u ω + d₂ * (knDelta h σ u ω) ^ 2) μ :=
    hI01.add hI2
  have hI0123 : Integrable (fun ω => d₀ + d₁ * knDelta h σ u ω + d₂ * (knDelta h σ u ω) ^ 2 +
      d₃ * (knDelta h σ u ω) ^ 3) μ := hI012.add hI3
  have hInt_rhs : Integrable (fun ω => d₀ + d₁ * knDelta h σ u ω + d₂ * (knDelta h σ u ω) ^ 2 +
      d₃ * (knDelta h σ u ω) ^ 3 + d₄ * (knDelta h σ u ω) ^ 4) μ := hI0123.add hI4
  have hint_le : ∫ ω, Real.exp (-5 * knBlockEnergy h σ u ω) ∂μ ≤
      d₀ + d₁ * (∫ ω, knDelta h σ u ω ∂μ) + d₂ * (∫ ω, (knDelta h σ u ω) ^ 2 ∂μ) +
      d₃ * (∫ ω, (knDelta h σ u ω) ^ 3 ∂μ) + d₄ * (∫ ω, (knDelta h σ u ω) ^ 4 ∂μ) := by
    refine (integral_mono_ae hInt_lhs hInt_rhs hae_le).trans_eq ?_
    rw [integral_add hI0123 hI4, integral_add hI012 hI3, integral_add hI01 hI2,
      integral_add hI0 hI1, integral_const, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  -- Plug in the exact 1st, 2nd, 3rd, and 4th central moments!
  have hm1 := hB.knDelta_integral u
  have hm2 := hB.knDelta_sq_integral (by norm_num : 0 < 32) u
  have hm3 := hB.knDelta_cube_integral_nonneg u
  have hm4 := hB.knDelta_fourth_integral_le (by norm_num : 0 < 32) u
  let S₄ : ℝ := ∑ j : Fin m, u j ^ 4
  let S₈ : ℝ := ∑ j : Fin m, u j ^ 8
  have hS4_sub_S8 : S₄ ^ 2 - S₈ ≤ S₄ * (1 - S₄) / 2 := by
    have hsimp := simplex_S4_sq_sub_S8_le_half_mul (p := fun j => u j ^ 2)
      (fun j => sq_nonneg _) hu
    have h2 : (∑ j : Fin m, (u j ^ 2) ^ 2) = S₄ := Finset.sum_congr rfl fun j _ => by ring
    have h4 : (∑ j : Fin m, (u j ^ 2) ^ 4) = S₈ := Finset.sum_congr rfl fun j _ => by ring
    rwa [h2, h4] at hsimp
  have hS4_nn : 0 ≤ S₄ := Finset.sum_nonneg fun _ _ => by positivity
  have hS4_le1 : S₄ ≤ 1 := by
    have h1 : ∀ j : Fin m, u j ^ 4 ≤ u j ^ 2 := fun j => by
      have hj : u j ^ 2 ≤ 1 := by
        rw [← hu]; exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (u j)]
    exact (Finset.sum_le_sum fun j _ => h1 j).trans_eq hu
  -- Bound the concave quadratic in `v = 1 - S₄ ∈ [0, 1]`!
  let v : ℝ := 1 - S₄
  have hv0 : 0 ≤ v := by linarith
  have hv1 : v ≤ 1 := by linarith
  have hm2' : ∫ ω, (knDelta h σ u ω) ^ 2 ∂μ = (1 / 16 : ℝ) * v := by
    rw [hm2, hu]; dsimp only [v, S₄]; norm_num
  have hm4' : ∫ ω, (knDelta h σ u ω) ^ 4 ∂μ ≤
      (1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2 := by
    have h1 : (8 / ((32 : ℕ) : ℝ)) * (S₄ ^ 2 - S₈) +
        (12 / ((32 : ℕ) : ℝ) ^ 2 + 48 / ((32 : ℕ) : ℝ) ^ 3) * ((1 : ℝ) ^ 2 - S₄) ^ 2 ≤
        (1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2 := by
      have hS4v : S₄ = 1 - v := by dsimp only [v]; ring
      push_cast; rw [hS4v] at hS4_sub_S8 ⊢
      nlinarith [hS4_sub_S8]
    rw [hu] at hm4
    exact hm4.trans h1
  -- Rational upper bounds on `d₀, d₂, d₄` from `1 / 149 < t < 1 / 148`:
  have hd0_le : d₀ ≤ 1 / 148 := ht_bounds.2.le
  have hd2_le : d₂ ≤ 2705 / 10000 := by
    dsimp only [d₂]; nlinarith [ht_bounds.1, ht_bounds.2, ht_pos]
  have hd4_le : d₄ ≤ 2231 / 10000 := by
    dsimp only [d₄]; nlinarith [ht_bounds.1, ht_bounds.2, ht_pos]
  have hd2_nn : 0 ≤ d₂ := by dsimp only [d₂]; nlinarith [ht_pos]
  have hd3_term : d₃ * (∫ ω, (knDelta h σ u ω) ^ 3 ∂μ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hd₃_nonpos hm3
  have hm4_nn : 0 ≤ (1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2 := by nlinarith
  have hstep1 : ∫ ω, Real.exp (-5 * knBlockEnergy h σ u ω) ∂μ ≤
      (1 / 148 : ℝ) + (2705 / 10000 : ℝ) * ((1 / 16 : ℝ) * v) +
      (2231 / 10000 : ℝ) * ((1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2) := by
    have h4_bound : d₄ * (∫ ω, (knDelta h σ u ω) ^ 4 ∂μ) ≤
        (2231 / 10000 : ℝ) * ((1 / 8 : ℝ) * (1 - v) * v + (27 / 2048 : ℝ) * v ^ 2) :=
      (mul_le_mul_of_nonneg_left hm4' hd₄_pos.le).trans
        (mul_le_mul_of_nonneg_right hd4_le hm4_nn)
    have h2_bound : d₂ * (∫ ω, (knDelta h σ u ω) ^ 2 ∂μ) ≤
        (2705 / 10000 : ℝ) * ((1 / 16 : ℝ) * v) := by
      rw [hm2']; exact mul_le_mul_of_nonneg_right hd2_le (by positivity)
    rw [hm1, mul_zero, add_zero] at hint_le
    linarith [hint_le, hd0_le, h2_bound, hd3_term, h4_bound]
  exact hstep1.trans (exp_neg_five_quad_bound v)

/-- **Case 1 unreduced lower tail for `s = 32, B = 32` (`n = 1024`) (0 axioms!):**
For any nonzero `w : Fin m → ℤ`, `Pr[∑ b, ‖J⁽ᵇ⁾ w‖₂² ≤ 5 · ‖w‖₂²] ≤ 2⁻¹²⁹`. -/
theorem IsKNMatrix.case1_lower_tail_32x32 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ} {h : Fin 32 → Fin m → Ω → Fin 32}
    {σ : Fin 32 → Fin m → Ω → ℤ} (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) (hw : w ≠ 0) :
    μ.real {ω | ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω ≤ 5 * sqNorm w} ≤
      (2 : ℝ) ^ (-(129 : ℤ)) := by
  have hsq_pos : 0 < sqNorm w := sqNorm_pos hw
  have hnorm_pos : 0 < l2Norm w := Real.sqrt_pos.mpr hsq_pos
  -- Normalize `u j = w j / l2Norm w` so `∑ u j ^ 2 = 1`.
  let u : Fin m → ℝ := fun j => (w j : ℝ) / l2Norm w
  have hu : ∑ j : Fin m, u j ^ 2 = 1 := by
    simp only [u, div_pow, ← Finset.sum_div, l2Norm_sq]
    exact div_self hsq_pos.ne'
  have hscale : ∀ b : Fin 32, ∀ ω : Ω,
      knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω =
        sqNorm w * knBlockEnergy (h b) (σ b) u ω := by
    intro b ω
    have hfun : (fun j : Fin m => (w j : ℝ)) = fun j => l2Norm w * u j := by
      funext j; simp only [u]; field_simp [hnorm_pos.ne']
    conv_lhs => rw [hfun, knBlockEnergy_smul, l2Norm_sq]
  -- Event equivalence: `∑ b, Y_b(w) ≤ 5 * ‖w‖₂²` ↔ `∑ b, Y_b(u) ≤ 5` ↔ `exp(-25) ≤ ∏ b, exp(-5 * Y_b(u))`.
  let Y : Fin 32 → Ω → ℝ := fun b ω => knBlockEnergy (h b) (σ b) u ω
  have hsub : {ω | ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω ≤ 5 * sqNorm w} ⊆
      {ω | Real.exp (-25) ≤ ∏ b : Fin 32, Real.exp (-5 * Y b ω)} := by
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω ⊢
    have hsum_le : ∑ b : Fin 32, Y b ω ≤ 5 := by
      have h1 : sqNorm w * ∑ b : Fin 32, Y b ω ≤ 5 * sqNorm w := by
        rw [Finset.mul_sum]; simpa [Y, hscale] using hω
      nlinarith
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.mpr ?_
    rw [← Finset.mul_sum]
    linarith
  -- Markov's inequality on `∏ b, exp(-5 * Y b)`!
  have hY_nn : ∀ b : Fin 32, ∀ ω : Ω, 0 ≤ Y b ω := fun b ω =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_ind : iIndepFun (fun b : Fin 32 => fun ω => Real.exp (-5 * Y b ω)) μ :=
    (hM.iIndepFun_energy u).comp (fun _ x => Real.exp (-5 * x))
      (fun _ => Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
  have hE_meas : ∀ b : Fin 32, AEStronglyMeasurable (fun ω => Real.exp (-5 * Y b ω)) μ := by
    intro b
    have hYb_meas : Measurable (Y b) := by
      refine Finset.measurable_sum Finset.univ fun r _ => ?_
      refine (Finset.measurable_sum Finset.univ fun j _ => ?_).pow_const 2
      exact (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then (p.2 : ℝ) * u j else 0)).comp
        (((hM.block b).hash_unif j).measurable.prodMk ((hM.block b).sign_rad j).measurable)
    exact (Real.continuous_exp.measurable.comp (measurable_const.mul hYb_meas)).aestronglyMeasurable
  have hprod_int : Integrable (fun ω => ∏ b : Fin 32, Real.exp (-5 * Y b ω)) μ := by
    have hm : AEStronglyMeasurable (fun ω => ∏ b : Fin 32, Real.exp (-5 * Y b ω)) μ :=
      Finset.aestronglyMeasurable_fun_prod Finset.univ fun b _ => hE_meas b
    refine Integrable.mono' (integrable_const 1) hm ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun b _ => Real.exp_pos _)]
    exact Finset.prod_le_one (fun b _ => (Real.exp_pos _).le) fun b _ =>
      Real.exp_le_one_iff.mpr (by nlinarith [hY_nn b ω])
  have hmarkov : μ.real {ω | Real.exp (-25) ≤ ∏ b : Fin 32, Real.exp (-5 * Y b ω)} ≤
      (∫ ω, (∏ b : Fin 32, Real.exp (-5 * Y b ω)) ∂μ) / Real.exp (-25) := by
    have hnn : 0 ≤ᵐ[μ] (fun ω => ∏ b : Fin 32, Real.exp (-5 * Y b ω)) :=
      Filter.Eventually.of_forall fun ω => Finset.prod_nonneg fun b _ => (Real.exp_pos _).le
    have h1 := mul_meas_ge_le_integral_of_nonneg hnn hprod_int (Real.exp (-25))
    exact (le_div_iff₀' (Real.exp_pos (-25))).mpr h1
  -- Factor `E[∏ b, exp(-5 * Y b)] = ∏ b, E[exp(-5 * Y b)] ≤ (269 / 10000)^32`.
  have hprod_eq : ∫ ω, (∏ b : Fin 32, Real.exp (-5 * Y b ω)) ∂μ =
      ∏ b : Fin 32, ∫ ω, Real.exp (-5 * Y b ω) ∂μ :=
    hE_ind.integral_fun_prod_eq_prod_integral hE_meas
  have hprod_le : (∏ b : Fin 32, ∫ ω, Real.exp (-5 * Y b ω) ∂μ) ≤ (269 / 10000 : ℝ) ^ 32 := by
    calc ∏ b : Fin 32, ∫ ω, Real.exp (-5 * Y b ω) ∂μ
        ≤ ∏ _b : Fin 32, (269 / 10000 : ℝ) :=
          Finset.prod_le_prod (fun b _ => integral_nonneg fun ω => (Real.exp_pos _).le)
            (fun b _ => (hM.block b).exp_neg_five_integral_le_32 u hu)
      _ = (269 / 10000 : ℝ) ^ 32 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Numerical closure: `exp(25) * (269 / 10000)^32 ≤ 2^{-129}` via `Real.exp_one_lt_d9`!
  have hexp25 : Real.exp 25 ≤ (2.7182818286 : ℝ) ^ 25 := by
    have h25 : Real.exp 25 = (Real.exp 1) ^ 25 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h25]
    exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)).le
  have hnum : Real.exp 25 * (269 / 10000 : ℝ) ^ 32 ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
    have h1 : (2.7182818286 : ℝ) ^ 25 * (269 / 10000 : ℝ) ^ 32 ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
      norm_num
    nlinarith [hexp25, show (0 : ℝ) ≤ (269 / 10000 : ℝ) ^ 32 by positivity]
  calc μ.real {ω | ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω ≤ 5 * sqNorm w}
      ≤ μ.real {ω | Real.exp (-25) ≤ ∏ b : Fin 32, Real.exp (-5 * Y b ω)} := measureReal_mono hsub
    _ ≤ (∫ ω, (∏ b : Fin 32, Real.exp (-5 * Y b ω)) ∂μ) / Real.exp (-25) := hmarkov
    _ = Real.exp 25 * (∏ b : Fin 32, ∫ ω, Real.exp (-5 * Y b ω) ∂μ) := by
        rw [hprod_eq, div_eq_mul_inv, Real.exp_neg, inv_inv, mul_comm]
    _ ≤ Real.exp 25 * (269 / 10000 : ℝ) ^ 32 :=
        mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos 25).le
    _ ≤ (2 : ℝ) ^ (-(129 : ℤ)) := hnum

/-! ### 5. Analytical Fejér tail bound for Case 3 (`L = 512`) -/

private theorem exp_neg_le_inv_quad_kn {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2) := by
  have h1 : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac] at h; linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos h1

private theorem exp_neg_le_inv_cubic_kn {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x + x ^ 2 / 2 + x ^ 3 / 6) := by
  have h1 : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, zero_add] at h
    have hfac2 : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac2, hfac3] at h; linarith
  have hpos : 0 < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by positivity
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ hpos h1

/-- Head (15 rational terms) + telescoping tail (`1 / (u*(u-1)) = 1/(u-1) - 1/u`) bound:
for ANY `L ≥ 16`, `1 + (2/L) ∑_{u=1}^{L-1} (L-u) exp(-u²/50) ≤ 16`. -/
theorem fejer_kn_numerator_le_16 {L : ℕ} (hL : 16 ≤ L) :
    1 + (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
      Real.exp (-((u : ℝ) ^ 2 / 50)) ≤ 16 := by
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  -- Drop `(L - u) / L ≤ 1`, leaving `1 + 2 ∑_{u=1}^{L-1} exp(-u²/50)`.
  have hdrop : (2 / (L : ℝ)) * ∑ u ∈ Finset.Ico 1 L, ((L - u : ℕ) : ℝ) *
        Real.exp (-((u : ℝ) ^ 2 / 50)) ≤
      2 * ∑ u ∈ Finset.Ico 1 L, Real.exp (-((u : ℝ) ^ 2 / 50)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u hu => ?_
    have hle : ((L - u : ℕ) : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (Nat.sub_le L u)
    have hdiv : ((L - u : ℕ) : ℝ) / (L : ℝ) ≤ 1 := (div_le_one hLpos).mpr hle
    have hexp : 0 ≤ Real.exp (-((u : ℝ) ^ 2 / 50)) := (Real.exp_pos _).le
    have hlhs : 2 / (L : ℝ) * (((L - u : ℕ) : ℝ) * Real.exp (-((u : ℝ) ^ 2 / 50))) =
        2 * (((L - u : ℕ) : ℝ) / (L : ℝ)) * Real.exp (-((u : ℝ) ^ 2 / 50)) := by ring
    rw [hlhs]
    nlinarith
  -- Split `Ico 1 L = Ico 1 16 ∪ Ico 16 L`.
  have hsplit : ∑ u ∈ Finset.Ico 1 L, Real.exp (-((u : ℝ) ^ 2 / 50)) =
      (∑ u ∈ Finset.Ico (1 : ℕ) 16, Real.exp (-((u : ℝ) ^ 2 / 50))) +
      (∑ u ∈ Finset.Ico 16 L, Real.exp (-((u : ℝ) ^ 2 / 50))) :=
    (Finset.sum_Ico_consecutive (f := fun u : ℕ => Real.exp (-((u : ℝ) ^ 2 / 50)))
      (by norm_num : 1 ≤ 16) hL).symm
  -- Head `u ∈ [1, 15]`: 15 small rational terms (`≈ 5.943 < 6`), evaluated directly by `norm_num`.
  have hhead : ∑ u ∈ Finset.Ico (1 : ℕ) 16, Real.exp (-((u : ℝ) ^ 2 / 50)) ≤ 6 := by
    calc ∑ u ∈ Finset.Ico (1 : ℕ) 16, Real.exp (-((u : ℝ) ^ 2 / 50))
        ≤ ∑ u ∈ Finset.Ico (1 : ℕ) 16,
            (1 / (1 + (u : ℝ) ^ 2 / 50 + ((u : ℝ) ^ 2 / 50) ^ 2 / 2 + ((u : ℝ) ^ 2 / 50) ^ 3 / 6)) :=
          Finset.sum_le_sum fun u _ => exp_neg_le_inv_cubic_kn (by positivity)
      _ ≤ 6 := by norm_num [Finset.sum_Ico_succ_top]
  -- Tail `u ≥ 16`: `exp(-u²/50) ≤ 5000 / u⁴ ≤ (5000 / 256) * (1/(u-1) - 1/u)`, telescoping to `≤ 5000/(256*15) < 3/2`!
  have htail : ∑ u ∈ Finset.Ico 16 L, Real.exp (-((u : ℝ) ^ 2 / 50)) ≤ 3 / 2 := by
    have hterm : ∀ u ∈ Finset.Ico 16 L,
        Real.exp (-((u : ℝ) ^ 2 / 50)) ≤
          (5000 / 256 : ℝ) * (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) := by
      intro u hu
      have hu16 : (16 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hu).1
      have h1 := exp_neg_le_inv_quad_kn (x := (u : ℝ) ^ 2 / 50) (by positivity)
      have h2 : (1 / (1 + (u : ℝ) ^ 2 / 50 + ((u : ℝ) ^ 2 / 50) ^ 2 / 2)) ≤
          5000 / (u : ℝ) ^ 4 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have h3 : 5000 / (u : ℝ) ^ 4 ≤ (5000 / 256 : ℝ) * (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) := by
        have hdiff : 1 / ((u : ℝ) - 1) - 1 / (u : ℝ) = 1 / (((u : ℝ) - 1) * (u : ℝ)) := by
          have hu0 : (u : ℝ) ≠ 0 := by linarith
          have hu1 : (u : ℝ) - 1 ≠ 0 := by linarith
          field_simp [hu0, hu1]; ring
        rw [hdiff]
        have hpos1 : 0 < (u : ℝ) ^ 4 := by positivity
        have hpos2 : 0 < ((u : ℝ) - 1) * (u : ℝ) := by nlinarith
        have hu2 : (256 : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
        have hden : 256 * (((u : ℝ) - 1) * (u : ℝ)) ≤ (u : ℝ) ^ 4 := by
          have hlt : ((u : ℝ) - 1) * (u : ℝ) ≤ (u : ℝ) ^ 2 := by nlinarith
          nlinarith
        have hrew : (5000 / 256 : ℝ) * (1 / (((u : ℝ) - 1) * (u : ℝ))) =
            5000 / (256 * (((u : ℝ) - 1) * (u : ℝ))) := by
          field_simp [hpos2.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      exact h1.trans (h2.trans h3)
    have htele : ∑ u ∈ Finset.Ico 16 L, (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) ≤ 1 / 15 := by
      have hshift : ∀ n : ℕ, 16 ≤ n →
          ∑ u ∈ Finset.Ico 16 n, (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) =
            1 / 15 - 1 / ((n : ℝ) - 1) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => simp; norm_num
        | succ k hk ih =>
          rw [Finset.sum_Ico_succ_top hk, ih]
          push_cast
          ring
      rw [hshift L hL]
      have hL1 : (0 : ℝ) < (L : ℝ) - 1 := by
        have : (16 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      have : 0 ≤ 1 / ((L : ℝ) - 1) := by positivity
      linarith
    calc ∑ u ∈ Finset.Ico 16 L, Real.exp (-((u : ℝ) ^ 2 / 50))
        ≤ ∑ u ∈ Finset.Ico 16 L, (5000 / 256 : ℝ) * (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = (5000 / 256 : ℝ) * ∑ u ∈ Finset.Ico 16 L, (1 / ((u : ℝ) - 1) - 1 / (u : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ (5000 / 256 : ℝ) * (1 / 15) := mul_le_mul_of_nonneg_left htele (by positivity)
      _ ≤ 3 / 2 := by norm_num
  linarith [hdrop, hsplit, hhead, htail]

/-! ### 6. Full 0-axiom 128-bit Kane–Nelson mod-`q` soundness theorem (`n = 1024 = 32 × 32`) -/

/-- **Complete 0-axiom 128-bit Kane–Nelson mod-`q` soundness theorem (`s = 32, B = 32, n = 1024`).**
For any modulus `q > 0`, any width `m`, any `32 × 32` Kane–Nelson matrix `(h, σ)` (`IsKNMatrix`),
any witness `w : Fin m → ℤ` in `(-q/2, q/2)^m`, and any norm threshold `0 < θ ≤ q / 56000` with
`θ ≤ ‖w‖₂`:
`Pr[‖J w mod q‖₂ ≤ √5 · θ] ≤ 2⁻¹²⁸`.

All three geometric cases are discharged unconditionally with **0 axioms** (no Berry–Esseen, no
Gaussian small-ball, no Gaussian heuristic):
* **Case 1 (`‖w‖₂ < q / 30`):** Hoeffding no-wrap union bound (`≤ 2⁻¹²⁹`) + 4-moment Rolle quartic
  Chernoff lower tail (`≤ 2⁻¹²⁹`).
* **Case 2 (`‖w‖∞ ≥ q / 2048`):** deterministic pigeonhole (`knBlock_case2_perBlock`) → `(1/32)^32 = 2⁻¹⁶⁰ ≤ 2⁻¹²⁸`.
* **Case 3 (`‖w‖₂ ≥ q / 30 ∧ ‖w‖∞ < q / 2048`):** block row-sum + Fejér kernel (`L = 512`,
  `knBlock_case3_perBlock`) → `(1/16)^32 = 2⁻¹²⁸`. -/
theorem knMatrix_modq_soundness_1024 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hq : 0 < q)
    {h : Fin 32 → Fin m → Ω → Fin 32} {σ : Fin 32 → Fin m → Ω → ℤ}
    (hM : IsKNMatrix h σ μ) (w : Fin m → ℤ) (θ : ℝ)
    (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 56000)
    (hw_le : ∀ j : Fin m, |(w j : ℝ)| ≤ (q : ℝ) / 2)
    (hwθ : θ ≤ l2Norm w) :
    μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ} ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc_nn : 0 ≤ Real.sqrt 5 * θ := by positivity
  have hsqrt5_lt : Real.sqrt 5 < 3 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hw_ne : w ≠ 0 := by
    intro h0
    have hl0 : l2Norm w = 0 := by
      rw [h0, l2Norm, sqNorm]; simp
    linarith
  -- Exhaustive 3-case geometric split on `w`:
  rcases lt_or_ge (l2Norm w) ((q : ℝ) / 30) with hcase1 | hlong
  · -- **CASE 1: `‖w‖₂ < q / 30`** (no-wrap union bound + 4-moment quartic Chernoff!)
    let E_wrap : Set Ω := {ω | ∃ (b : Fin 32) (r : Fin 32),
      (q : ℝ) / 2 ≤ |(knBlockCoord (h b) (σ b) w r ω : ℝ)|}
    let E_lo : Set Ω := {ω | ∑ b : Fin 32, knBlockEnergy (h b) (σ b) (fun j => (w j : ℝ)) ω ≤ 5 * sqNorm w}
    have hcov : {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ} ⊆ E_lo ∪ E_wrap := by
      intro ω hω
      by_cases hwrap : ω ∈ E_wrap
      · exact Or.inr hwrap
      · left
        simp only [E_wrap, Set.mem_setOf_eq, not_exists, not_le] at hwrap
        simp only [E_lo, Set.mem_setOf_eq]
        rw [← knMatrixModL2Norm_sq_eq_sum_energy hq hwrap]
        have hmat : knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ := hω
        have hmat_nn : 0 ≤ knMatrixModL2Norm h σ w q ω := Real.sqrt_nonneg _
        have hsq1 : (knMatrixModL2Norm h σ w q ω) ^ 2 ≤ (Real.sqrt 5 * θ) ^ 2 := by nlinarith
        have hsq2 : (Real.sqrt 5 * θ) ^ 2 = 5 * θ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
        have hθ_sq : θ ^ 2 ≤ sqNorm w := by
          rw [← l2Norm_sq]; nlinarith [hwθ, hθ]
        nlinarith [hsq1, hsq2, hθ_sq]
    have hlo_prob : μ.real E_lo ≤ (2 : ℝ) ^ (-(129 : ℤ)) :=
      hM.case1_lower_tail_32x32 w hw_ne
    have hwrap_prob : μ.real E_wrap ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by
      have h1 := hM.prob_exists_coord_ge_le w (ε := (q : ℝ) / 2) (by positivity)
      have hsq_pos : 0 < sqNorm w := sqNorm_pos hw_ne
      have hsq_lt : sqNorm w < (q : ℝ) ^ 2 / 900 := by
        rw [← l2Norm_sq]; nlinarith [hcase1, l2Norm_nonneg w, hqpos]
      have hexp_arg : (110 : ℝ) ≤ ((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hsq_lt]
      have hexp_le : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) ≤ (2 : ℝ) ^ (-(154 : ℤ)) := by
        have h110 : Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) ≤ Real.exp (-110) := by
          apply Real.exp_le_exp.mpr
          have : -((q : ℝ) / 2) ^ 2 / (2 * sqNorm w) = -(((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := by ring
          rw [this]; linarith
        have h110_bound : Real.exp (-110) ≤ (2 : ℝ) ^ (-(154 : ℤ)) := by
          have he5 : (128 : ℝ) ≤ Real.exp 5 := by
            have := exp_neg_five_bounds.2
            rw [Real.exp_neg, one_div] at this
            have hinv : (148 : ℝ) < Real.exp 5 := by
              have hlt := (inv_lt_inv₀ (Real.exp_pos 5) (by norm_num : (0 : ℝ) < 148)).mp this
              exact hlt
            linarith
          have he110 : (2 : ℝ) ^ (154 : ℕ) ≤ Real.exp 110 := by
            have h128 : (2 : ℝ) ^ (154 : ℕ) = (128 : ℝ) ^ (22 : ℕ) := by norm_num
            have h110' : Real.exp 110 = (Real.exp 5) ^ (22 : ℕ) := by
              rw [← Real.exp_nat_mul]; norm_num
            rw [h128, h110']
            exact pow_le_pow_left₀ (by norm_num) he5 22
          rw [Real.exp_neg, zpow_neg, show (154 : ℤ) = ((154 : ℕ) : ℤ) from rfl, zpow_natCast]
          exact inv_anti₀ (by positivity) he110
        exact h110.trans h110_bound
      calc μ.real E_wrap
          ≤ 2 * (((32 : ℕ) : ℝ) * ((32 : ℕ) : ℝ)) * Real.exp (-((q : ℝ) / 2) ^ 2 / (2 * sqNorm w)) := h1
        _ ≤ 2 * (((32 : ℕ) : ℝ) * ((32 : ℕ) : ℝ)) * (2 : ℝ) ^ (-(154 : ℤ)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
        _ ≤ (2 : ℝ) ^ (-(129 : ℤ)) := by norm_num
    calc μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ}
        ≤ μ.real (E_lo ∪ E_wrap) := measureReal_mono hcov
      _ ≤ μ.real E_lo + μ.real E_wrap := measureReal_union_le _ _
      _ ≤ (2 : ℝ) ^ (-(129 : ℤ)) + (2 : ℝ) ^ (-(129 : ℤ)) := add_le_add hlo_prob hwrap_prob
      _ = (2 : ℝ) ^ (-(128 : ℤ)) := by norm_num
  · rcases le_or_gt ((q : ℝ) / 2048) (normInf w : ℝ) with hcase2 | hcase3
    · -- **CASE 2: `‖w‖∞ ≥ q / 2048`** (peaked witness → `(1/32)^32 = 2⁻¹⁶⁰ ≤ 2⁻¹²⁸`!)
      -- Extract `j₀ : Fin m` achieving `normInf w`.
      have hne_m : Nonempty (Fin m) := by
        by_contra hempty
        have h0 : w = 0 := funext fun j => (hempty ⟨j⟩).elim
        exact hw_ne h0
      obtain ⟨j0, _, hj0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin m))
        (fun j => (w j).natAbs) Finset.univ_nonempty
      have hj0_eq : (normInf w : ℝ) = |(w j0 : ℝ)| := by
        have hsup : Finset.univ.sup (fun j : Fin m => (w j).natAbs) = (w j0).natAbs :=
          le_antisymm (Finset.sup_le fun j _ => hj0_max j (Finset.mem_univ j))
            (Finset.le_sup (f := fun j : Fin m => (w j).natAbs) (Finset.mem_univ j0))
        simp only [normInf, hsup]
        rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      have hw0_gt : 2 * (Real.sqrt 5 * θ) < |(w j0 : ℝ)| := by
        rw [← hj0_eq]; nlinarith [hcase2, hθq, hsqrt5_lt, hqpos]
      let T : Fin 32 → Set (Fin 32 → ℤ) :=
        fun _ => {v | l2Norm (fun r => centeredMod q (v r)) ≤ Real.sqrt 5 * θ}
      have hsub : {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ} ⊆
          {ω | ∀ b : Fin 32, knBlockVec (h b) (σ b) w ω ∈ T b} := fun ω hω b =>
        knBlockModL2Norm_le_of_matrix_le hc_nn hω b
      have hper : ∀ b : Fin 32, μ.real {ω | knBlockVec (h b) (σ b) w ω ∈ T b} ≤ 1 / (32 : ℝ) := by
        intro b
        let restFn : ({j : Fin m // j ≠ j0} → Fin 32) × (Fin m → ℤ) → (Fin 32 → ℤ) × ℤ :=
          fun p => (fun r => ∑ j ∈ (Finset.univ.erase j0).attach,
            if p.1 ⟨j.1, (Finset.mem_erase.mp j.2).1⟩ = r then p.2 j.1 * w j.1 else 0, p.2 j0)
        have hrest_eq : (fun ω => ((fun r : Fin 32 =>
            ∑ j ∈ Finset.univ.erase j0, if h b j ω = r then σ b j ω * w j else 0), σ b j0 ω)) =
            restFn ∘ fun ω => (fun j : {j : Fin m // j ≠ j0} => h b j ω, fun j : Fin m => σ b j ω) := by
          funext ω
          simp only [Function.comp_def, restFn, Prod.mk.injEq, and_true]
          funext r
          exact (Finset.sum_attach (Finset.univ.erase j0)
            (fun j => if h b j ω = r then σ b j ω * w j else 0)).symm
        have hRestMeas : Measurable (fun ω => fun r : Fin 32 =>
            ∑ j ∈ Finset.univ.erase j0, if h b j ω = r then σ b j ω * w j else 0) :=
          measurable_pi_lambda _ fun r => Finset.measurable_sum _ fun j _ =>
            (Measurable.of_discrete (f := fun p : Fin 32 × ℤ => if p.1 = r then p.2 * w j else 0)).comp
              (((hM.block b).hash_unif j).measurable.prodMk ((hM.block b).sign_rad j).measurable)
        have hRestIndep : IndepFun (h b j0) (fun ω => ((fun r : Fin 32 =>
            ∑ j ∈ Finset.univ.erase j0, if h b j ω = r then σ b j ω * w j else 0), σ b j0 ω)) μ := by
          rw [hrest_eq]
          exact ((hM.block b).indep_hash_rest j0).comp (φ := id) (ψ := restFn)
            measurable_id Measurable.of_discrete
        have h2 := knBlock_case2_perBlock hq (h b) (σ b) w j0 (hw_le j0) hw0_gt
          ((hM.block b).hash_unif j0) ((hM.block b).sign_rad j0) hRestMeas hRestIndep
        have hsub_b : {ω | knBlockVec (h b) (σ b) w ω ∈ T b} ⊆
            {ω | ∀ r : Fin 32, |(centeredMod q (knBlockCoord (h b) (σ b) w r ω) : ℝ)| ≤ Real.sqrt 5 * θ} := by
          intro ω hω r
          exact abs_coord_le_of_l2Norm_le hc_nn hω r
        exact (measureReal_mono hsub_b).trans (by simpa using h2)
      have hprod := knMatrix_iInter_blocks_le h σ w (hM.iIndepFun_blockVec w) hper
      calc μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ}
          ≤ μ.real {ω | ∀ b : Fin 32, knBlockVec (h b) (σ b) w ω ∈ T b} := measureReal_mono hsub
        _ ≤ (1 / (32 : ℝ)) ^ 32 := hprod
        _ ≤ (2 : ℝ) ^ (-(128 : ℤ)) := by norm_num
    · -- **CASE 3: `‖w‖₂ ≥ q / 30 ∧ ‖w‖∞ < q / 2048`** (row-sum + Fejér `L = 512` → `(1/16)^32 = 2⁻¹²⁸`!)
      let T : Fin 32 → Set (Fin 32 → ℤ) :=
        fun _ => {v | l2Norm (fun r => centeredMod q (v r)) ≤ Real.sqrt 5 * θ}
      have hsub : {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ} ⊆
          {ω | ∀ b : Fin 32, knBlockVec (h b) (σ b) w ω ∈ T b} := fun ω hω b =>
        knBlockModL2Norm_le_of_matrix_le hc_nn hω b
      have hw_inf : ∀ j : Fin m,
          2 * Real.pi * ((512 : ℕ) : ℝ) * |(w j : ℝ)| / (q : ℝ) ≤ Real.pi / 2 := by
        intro j
        have hj_le : |(w j : ℝ)| ≤ (normInf w : ℝ) := by
          unfold normInf
          have hnat : (w j).natAbs ≤ Finset.univ.sup (fun k : Fin m => (w k).natAbs) :=
            Finset.le_sup (f := fun k : Fin m => (w k).natAbs) (Finset.mem_univ j)
          have hcast : ((w j).natAbs : ℝ) ≤
              ((Finset.univ.sup (fun k : Fin m => (w k).natAbs) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
          have habs : ((w j).natAbs : ℝ) = |(w j : ℝ)| := by
            rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
          rwa [habs] at hcast
        push_cast
        rw [div_le_iff₀ hqpos]
        nlinarith [Real.pi_pos, hj_le, hcase3]
      have hsqrt160 : Real.sqrt (32 : ℝ) * Real.sqrt 5 < 13 := by
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32), Real.sqrt_lt' (by norm_num)]
        norm_num
      have harg_le_pi4 :
          2 * Real.pi * ((512 : ℕ) : ℝ) * (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ) ≤
            Real.pi / 4 := by
        push_cast
        rw [div_le_iff₀ hqpos]
        have h1 : Real.sqrt 32 * (Real.sqrt 5 * θ) ≤ 13 * ((q : ℝ) / 56000) := by
          have hmul : Real.sqrt 32 * Real.sqrt 5 * θ ≤ 13 * ((q : ℝ) / 56000) := by
            nlinarith [hsqrt160, hθ, hθq]
          linarith
        nlinarith [Real.pi_pos, h1]
      have hsmall :
          2 * Real.pi * ((512 : ℕ) : ℝ) * (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ) <
            Real.pi / 2 := by
        linarith [Real.pi_pos, harg_le_pi4]
      have hsq_ge : (q : ℝ) ^ 2 / 900 ≤ sqNorm w := by
        rw [← l2Norm_sq]; nlinarith [hlong, hqpos]
      have hpi2 : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      have hper : ∀ b : Fin 32, μ.real {ω | knBlockVec (h b) (σ b) w ω ∈ T b} ≤ 1 / (16 : ℝ) := by
        intro b
        have hSigReal : iIndepFun (fun j : Fin m => fun ω => (σ b j ω : ℝ)) μ :=
          (hM.block b).sign_indep.comp (fun _ (z : ℤ) => (z : ℝ)) (fun _ => Measurable.of_discrete)
        have hf := knBlock_case3_perBlock (L := 512) (B := 32) (by norm_num) hq (h b) (σ b) w hc_nn
          (fun j => (hM.block b).sign_rad j) hSigReal hw_inf hsmall
        -- Bound numerator by `16` and denominator by `512 * cos²(π/4) = 256` → ratio `≤ 16/256 = 1/16`!
        have hnum_le : 1 + (2 / ((512 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 512, ((512 - u : ℕ) : ℝ) *
              Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2)) ≤ 16 := by
          refine le_trans ?_ (fejer_kn_numerator_le_16 (L := 512) (by norm_num))
          refine add_le_add (le_refl 1) (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
            (by positivity))
          have hexp_arg : (u : ℝ) ^ 2 / 50 ≤
              2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2 := by
            rw [le_div_iff₀ (pow_pos hqpos 2)]
            have h1 : (1 / 50 : ℝ) * (q : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 * sqNorm w := by
              nlinarith [hpi2, hsq_ge, sqNorm_nonneg w]
            have hu2 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := sq_nonneg _
            nlinarith [mul_le_mul_of_nonneg_right h1 hu2]
          exact Real.exp_le_exp.mpr (by linarith)
        have harg_nn : 0 ≤ 2 * Real.pi * ((512 : ℕ) : ℝ) *
            (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ) := by positivity
        have hcos_ge : Real.cos (Real.pi / 4) ≤
            Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) :=
          Real.cos_le_cos_of_nonneg_of_le_pi harg_nn (by linarith [Real.pi_pos]) harg_le_pi4
        have hcos_pi4_sq : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
          rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        have hcos_pi4_nn : 0 ≤ Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
        have hdenom_ge : (256 : ℝ) ≤ ((512 : ℕ) : ℝ) *
            Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) ^ 2 := by
          have hsq_cos : (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) ^ 2 := by
            rw [← hcos_pi4_sq]; nlinarith [hcos_ge, hcos_pi4_nn]
          push_cast; linarith
        have hratio_le :
            (1 + (2 / ((512 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 512, ((512 - u : ℕ) : ℝ) *
              Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
            (((512 : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) ^ 2) ≤ 1 / 16 := by
          rw [div_le_iff₀ (by linarith : (0 : ℝ) < ((512 : ℕ) : ℝ) *
            Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) ^ 2)]
          linarith [hnum_le, hdenom_ge]
        have hf' : μ.real {ω | knBlockVec (h b) (σ b) w ω ∈ T b} ≤
            (1 + (2 / ((512 : ℕ) : ℝ)) * ∑ u ∈ Finset.Ico 1 512, ((512 - u : ℕ) : ℝ) *
              Real.exp (-(2 * Real.pi ^ 2 * (u : ℝ) ^ 2 * sqNorm w / (q : ℝ) ^ 2))) /
            (((512 : ℕ) : ℝ) * Real.cos (2 * Real.pi * ((512 : ℕ) : ℝ) *
              (Real.sqrt ((32 : ℕ) : ℝ) * (Real.sqrt 5 * θ)) / (q : ℝ)) ^ 2) := by
          simpa [T, knBlockModL2Norm, knBlockVec] using hf
        exact hf'.trans hratio_le
      have hprod := knMatrix_iInter_blocks_le h σ w (hM.iIndepFun_blockVec w) hper
      calc μ.real {ω | knMatrixModL2Norm h σ w q ω ≤ Real.sqrt 5 * θ}
          ≤ μ.real {ω | ∀ b : Fin 32, knBlockVec (h b) (σ b) w ω ∈ T b} := measureReal_mono hsub
        _ ≤ (1 / (16 : ℝ)) ^ 32 := hprod
        _ = (2 : ℝ) ^ (-(128 : ℤ)) := by norm_num

end Talon.KaneNelson
