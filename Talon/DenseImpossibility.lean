/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.Defs
import Talon.Case3Fourier
import Talon.KaneNelson

/-!
# Dense `Bin₁` ℓ∞ counterexamples and 256-row impossibility barrier (0 axioms)

Machine-checked proofs of Proposition 3.1 (two-sparse counterexample to Orthus v1 Theorem 6) and
Theorem 3.2 (four-sparse impossibility barrier for 256-row dense `Bin₁` ℓ∞ projections at any
threshold `γ θ ≥ ⌈θ / 2⌉`) for any `IsChiMatrix J μ`, with **0 axioms** and **0 `sorry`**:

* `dense_two_sparse_counterexample`: on `w = (u, u, 0, …, 0)` with `u = ⌈θ / √2⌉` (`31 ≤ θ ≤ q/91`),
  every row passes `|centeredMod q (Jw)ᵢ| ≤ 0.74 θ` with probability `7 / 8`, so all 256 rows pass
  with exact probability `(7 / 8)^256 > 2^{-50}`.
* `dense_four_sparse_perRow`: for 4 independent `χ` entries, `Pr[|X₀ + X₁ + X₂ + X₃| ≤ 1] = 91 / 128`.
* `dense_linf_256_impossible`: on `w = (u, u, u, u, 0, …, 0)` with `u = ⌈θ / 2⌉` (`0 < θ ≤ q/8`)
  and any `γ θ ≥ u`, all 256 rows pass `|centeredMod q (Jw)ᵢ| ≤ γ θ` with probability at least
  `(91 / 128)^256 > 2^{-127}`.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon

/-! ### 1. Exact atom probabilities and finite tuple decomposition for `IsChiEntry` -/

/-- For any `χ` entry `X`, `Pr[X = 0] = 1 / 2`. -/
theorem IsChiEntry.prob_zero_eq_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : IsChiEntry X μ) :
    μ.real {ω | X ω = 0} = 1 / 2 := by
  have hp := h.prob_one_eq_quarter
  have hdisj01 : Disjoint {ω | X ω = 0} {ω | X ω = 1} := by
    rw [Set.disjoint_left]; intro ω h0 h1; simp only [Set.mem_setOf_eq] at h0 h1; linarith
  have hdisj01m : Disjoint ({ω | X ω = 0} ∪ {ω | X ω = 1}) {ω | X ω = -1} := by
    rw [Set.disjoint_left]; intro ω h01 hm1
    simp only [Set.mem_union, Set.mem_setOf_eq] at h01 hm1
    rcases h01 with h0 | h1 <;> linarith
  have hm0 : NullMeasurableSet {ω | X ω = 0} μ :=
    h.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 0)
  have hm1 : NullMeasurableSet {ω | X ω = 1} μ :=
    h.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton 1)
  have hmm1 : NullMeasurableSet {ω | X ω = -1} μ :=
    h.aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton (-1))
  have huniv_ae : (({ω | X ω = 0} ∪ {ω | X ω = 1}) ∪ {ω | X ω = -1} : Set Ω) =ᵐ[μ] Set.univ := by
    filter_upwards [h.mem] with ω hω
    apply propext
    change ((X ω = 0 ∨ X ω = 1) ∨ X ω = -1) ↔ True
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω
    tauto
  have h1 : μ.real (({ω | X ω = 0} ∪ {ω | X ω = 1}) ∪ {ω | X ω = -1}) = 1 := by
    rw [measureReal_def, measure_congr huniv_ae, measure_univ, ENNReal.toReal_one]
  have h2 : μ.real (({ω | X ω = 0} ∪ {ω | X ω = 1}) ∪ {ω | X ω = -1}) =
      μ.real {ω | X ω = 0} + μ.real {ω | X ω = 1} + μ.real {ω | X ω = -1} := by
    rw [measureReal_def, measure_union₀ hmm1 hdisj01m.aedisjoint,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_union₀ hm1 hdisj01.aedisjoint,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  linarith [h1, h2, hp.1, hp.2]

/-- Single-atom probability weight of `χ` at `z ∈ {-1, 0, 1}`. -/
def chiAtomWeight (z : ℤ) : ℚ := if z = 0 then 1 / 2 else 1 / 4

/-- Exact probability that a `χ` entry hits `z ∈ {-1, 0, 1}`. -/
theorem IsChiEntry.prob_eq_atomWeight {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (h : IsChiEntry X μ) {z : ℤ}
    (hz : z ∈ ({-1, 0, 1} : Finset ℤ)) :
    μ.real {ω | X ω = (z : ℝ)} = (chiAtomWeight z : ℝ) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · simp [chiAtomWeight, h.prob_one_eq_quarter.2]
  · simp [chiAtomWeight, h.prob_zero_eq_half]
  · simp [chiAtomWeight, h.prob_one_eq_quarter.1]

/-- Combinatorial identity over `{-1, 0, 1}⁴`: the probability that four independent `Bin₁`
variables satisfy `|S₄| ≤ 1` equals `91 / 128` (instant 4-nested sum via `norm_num`, zero axioms). -/
private theorem four_sparse_rat_sum :
    (∑ v ∈ (Fintype.piFinset fun _ : Fin 4 => ({-1, 0, 1} : Finset ℤ)).filter
        (fun v => |∑ k : Fin 4, v k| ≤ 1),
      ∏ k : Fin 4, chiAtomWeight (v k)) = (91 / 128 : ℚ) := by
  let S : Finset ℤ := {-1, 0, 1}
  -- Rewrite the filtered `piFinset` sum into an explicit 4-fold nested sum over `{-1, 0, 1}`.
  have hrew : (∑ v ∈ (Fintype.piFinset fun _ : Fin 4 => S).filter
        (fun v => |∑ k : Fin 4, v k| ≤ 1),
      ∏ k : Fin 4, chiAtomWeight (v k)) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        if |a + b + c + d| ≤ 1 then
          chiAtomWeight a * chiAtomWeight b * chiAtomWeight c * chiAtomWeight d
        else 0 := by
    rw [Finset.sum_filter]
    let e : (ℤ × ℤ × ℤ × ℤ) → (Fin 4 → ℤ) := fun t k =>
      match k with
      | ⟨0, _⟩ => t.1
      | ⟨1, _⟩ => t.2.1
      | ⟨2, _⟩ => t.2.2.1
      | ⟨3, _⟩ => t.2.2.2
    have hbij : (∑ v ∈ Fintype.piFinset (fun _ : Fin 4 => S),
        if |∑ k : Fin 4, v k| ≤ 1 then ∏ k : Fin 4, chiAtomWeight (v k) else 0) =
        ∑ t ∈ S ×ˢ (S ×ˢ (S ×ˢ S)),
          if |t.1 + t.2.1 + t.2.2.1 + t.2.2.2| ≤ 1 then
            chiAtomWeight t.1 * chiAtomWeight t.2.1 * chiAtomWeight t.2.2.1 * chiAtomWeight t.2.2.2
          else 0 := by
      symm
      refine Finset.sum_bij (fun t _ => e t) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_product] at ht
        rw [Fintype.mem_piFinset]
        intro k; fin_cases k <;> simp [e, ht]
      · intro t₁ _ t₂ _ h
        have h0 := congrFun h 0; have h1 := congrFun h 1
        have h2 := congrFun h 2; have h3 := congrFun h 3
        simp only [e] at h0 h1 h2 h3
        exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))
      · intro v hv
        rw [Fintype.mem_piFinset] at hv
        refine ⟨(v 0, v 1, v 2, v 3), ?_, ?_⟩
        · simp only [Finset.mem_product]; exact ⟨hv 0, hv 1, hv 2, hv 3⟩
        · funext k; fin_cases k <;> rfl
      · intro t _
        have hs : ∑ k : Fin 4, e t k = t.1 + t.2.1 + t.2.2.1 + t.2.2.2 := by
          simp [Fin.sum_univ_four, e]
        have hp : ∏ k : Fin 4, chiAtomWeight (e t k) =
            chiAtomWeight t.1 * chiAtomWeight t.2.1 * chiAtomWeight t.2.2.1 * chiAtomWeight t.2.2.2 := by
          simp [Fin.prod_univ_four, e, mul_assoc]
        rw [hs, hp]
    rw [hbij]
    simp only [Finset.sum_product]
  rw [hrew]
  simp only [S, chiAtomWeight]
  norm_num

/-- **Four-sparse per-row pass probability (`= 91 / 128`).**
For four jointly independent `χ` entries `X : Fin 4 → Ω → ℝ`,
`Pr[|X₀ + X₁ + X₂ + X₃| ≤ 1] = 91 / 128`. -/
theorem dense_four_sparse_perRow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Fin 4 → Ω → ℝ}
    (hX : ∀ k, IsChiEntry (X k) μ) (hInd : iIndepFun X μ) :
    μ.real {ω | |∑ k : Fin 4, X k ω| ≤ 1} = 91 / 128 := by
  classical
  let A : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => ({-1, 0, 1} : Finset ℤ)
  let G : Finset (Fin 4 → ℤ) := A.filter (fun v => |∑ k : Fin 4, v k| ≤ 1)
  let cell : (Fin 4 → ℤ) → Set Ω := fun v => ⋂ k : Fin 4, {ω | X k ω = (v k : ℝ)}
  have hcell_nm : ∀ v : Fin 4 → ℤ, NullMeasurableSet (cell v) μ := fun v =>
    NullMeasurableSet.iInter fun k =>
      (hX k).aemeasurable.nullMeasurableSet_preimage (MeasurableSet.singleton (v k : ℝ))
  have hcell_prob : ∀ v ∈ A, μ.real (cell v) = ∏ k : Fin 4, (chiAtomWeight (v k) : ℝ) := by
    intro v hv
    have hv' : ∀ k, v k ∈ ({-1, 0, 1} : Finset ℤ) := by
      simpa [A, Fintype.mem_piFinset] using hv
    have hprod : μ (cell v) = ∏ k : Fin 4, μ {ω | X k ω = (v k : ℝ)} := by
      have hpre : cell v = ⋂ k : Fin 4, X k ⁻¹' {(v k : ℝ)} := rfl
      rw [hpre]
      exact hInd.meas_iInter fun k => ⟨{(v k : ℝ)}, MeasurableSet.singleton _, rfl⟩
    rw [measureReal_def, hprod, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    change μ.real {ω | X k ω = (v k : ℝ)} = _
    exact (hX k).prob_eq_atomWeight (hv' k)
  have hdisj : Set.PairwiseDisjoint (↑G : Set (Fin 4 → ℤ)) cell := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    apply hne
    funext k
    have hk1 : X k ω = (v₁ k : ℝ) := Set.mem_iInter.mp h1 k
    have hk2 : X k ω = (v₂ k : ℝ) := Set.mem_iInter.mp h2 k
    exact_mod_cast hk1.symm.trans hk2
  have hae_all : ∀ᵐ ω ∂μ, ∀ k : Fin 4, X k ω ∈ ({-1, 0, 1} : Set ℝ) :=
    ae_all_iff.mpr fun k => (hX k).mem
  have heq_ae : ({ω | |∑ k : Fin 4, X k ω| ≤ 1} : Set Ω) =ᵐ[μ] ⋃ v ∈ G, cell v := by
    filter_upwards [hae_all] with ω hω
    apply propext
    constructor
    · intro hle
      have hex : ∀ k : Fin 4, ∃ z : ℤ, z ∈ ({-1, 0, 1} : Finset ℤ) ∧ X k ω = (z : ℝ) := by
        intro k
        have hk := hω k
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
        rcases hk with h1 | h1 | h1
        · exact ⟨-1, by simp, by simpa using h1⟩
        · exact ⟨0, by simp, by simpa using h1⟩
        · exact ⟨1, by simp, by simpa using h1⟩
      choose v hv_mem hv_eq using hex
      refine Set.mem_biUnion ?_ (Set.mem_iInter.mpr hv_eq)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hv_mem, ?_⟩
      have hsum : (∑ k : Fin 4, X k ω) = ((∑ k : Fin 4, v k : ℤ) : ℝ) := by
        simp [hv_eq]
      change |∑ k : Fin 4, X k ω| ≤ 1 at hle
      rw [hsum] at hle
      exact_mod_cast hle
    · intro hmem
      obtain ⟨v, hvG, hv_cell⟩ := Set.mem_iUnion₂.mp hmem
      have hvk : ∀ k : Fin 4, X k ω = (v k : ℝ) := Set.mem_iInter.mp hv_cell
      have hvle : |∑ k : Fin 4, v k| ≤ 1 := (Finset.mem_filter.mp hvG).2
      have hsum : (∑ k : Fin 4, X k ω) = ((∑ k : Fin 4, v k : ℤ) : ℝ) := by
        simp [hvk]
      change |∑ k : Fin 4, X k ω| ≤ 1
      rw [hsum]
      exact_mod_cast hvle
  have hmeas_eq : μ.real {ω | |∑ k : Fin 4, X k ω| ≤ 1} = μ.real (⋃ v ∈ G, cell v) :=
    congrArg ENNReal.toReal (measure_congr heq_ae)
  have hunion_sum : μ (⋃ v ∈ G, cell v) = ∑ v ∈ G, μ (cell v) :=
    measure_biUnion_finset₀
      (fun v₁ hv₁ v₂ hv₂ hne => (hdisj hv₁ hv₂ hne).aedisjoint)
      (fun v _ => hcell_nm v)
  rw [hmeas_eq, measureReal_def, hunion_sum, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have hterm : ∑ v ∈ G, (μ (cell v)).toReal =
      ∑ v ∈ G, ∏ k : Fin 4, (chiAtomWeight (v k) : ℝ) :=
    Finset.sum_congr rfl fun v hv => hcell_prob v (Finset.mem_filter.mp hv).1
  rw [hterm]
  have hcast : (∑ v ∈ G, ∏ k : Fin 4, (chiAtomWeight (v k) : ℝ)) =
      ((∑ v ∈ G, ∏ k : Fin 4, chiAtomWeight (v k) : ℚ) : ℝ) := by
    push_cast; rfl
  rw [hcast, four_sparse_rat_sum]
  norm_num

/-! ### 2. Full 256-row product lift for `IsChiMatrix` -/

/-- Exact product over 256 independent rows of an `IsChiMatrix` for any fixed target set `S ⊆ ℤ`. -/
theorem IsChiMatrix.prob_all_rows_mem {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (w : Fin m → ℤ) (S : Set ℤ) {p : ℝ}
    (hrow : ∀ i : Fin n, μ.real {ω | projCoord J w i ω ∈ S} = p) :
    μ.real {ω | ∀ i : Fin n, projCoord J w i ω ∈ S} = p ^ n := by
  have hInd := hJ.iIndepFun_projCoord w
  have hset : {ω | ∀ i : Fin n, projCoord J w i ω ∈ S} = ⋂ i : Fin n, projCoord J w i ⁻¹' S := by
    ext ω; simp
  have hprod : μ (⋂ i : Fin n, projCoord J w i ⁻¹' S) = ∏ i : Fin n, μ (projCoord J w i ⁻¹' S) :=
    hInd.meas_iInter fun i => ⟨S, MeasurableSet.of_discrete, rfl⟩
  rw [hset, measureReal_def, hprod, ENNReal.toReal_prod]
  have hcongr : ∏ i : Fin n, (μ (projCoord J w i ⁻¹' S)).toReal = ∏ _i : Fin n, p :=
    Finset.prod_congr rfl fun i _ => hrow i
  rw [hcongr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### 3. Proposition 3.1 (Two-sparse counterexample to Orthus v1 Theorem 6) -/

/-- **Proposition 3.1 (Two-sparse counterexample, 0 axioms).**
For any `IsChiMatrix J μ` with 256 rows and width `m ≥ 2`, any `31 ≤ θ ≤ q / 91`, setting
`u = ⌈θ / √2⌉` and `w = (u, u, 0, …, 0)`:
1. `w` is balanced mod `q` (`∀ j, |wⱼ| < q / 2`) and satisfies `‖w‖₂ ≥ θ`;
2. `Pr[∀ i, |centeredMod q (Jw)ᵢ| ≤ 0.74 θ] = (7 / 8)^256 > 2^{-50}`. -/
theorem dense_two_sparse_counterexample {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hm : 2 ≤ m) (hq : 0 < q)
    {J : Ω → Matrix (Fin 256) (Fin m) ℤ} (hJ : IsChiMatrix J μ)
    {θ : ℝ} (hθ31 : 31 ≤ θ) (hθq : θ ≤ (q : ℝ) / 91) :
    let u : ℤ := Int.ceil (θ / Real.sqrt 2)
    let w : Fin m → ℤ := fun j => if j.1 < 2 then u else 0
    (∀ j : Fin m, |(w j : ℝ)| < (q : ℝ) / 2) ∧
    θ ≤ l2Norm w ∧
    μ.real {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ (74 / 100 : ℝ) * θ} =
      (7 / 8 : ℝ) ^ 256 ∧
    (2 : ℝ) ^ (-(50 : ℤ)) < (7 / 8 : ℝ) ^ 256 := by
  intro u w
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_gt : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt2_lt : Real.sqrt 2 < (142 / 100 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hu_ge : θ / Real.sqrt 2 ≤ (u : ℝ) := Int.le_ceil _
  have hu_lt : (u : ℝ) < θ / Real.sqrt 2 + 1 := Int.ceil_lt_add_one _
  have hu_pos : (0 : ℝ) < (u : ℝ) := lt_of_lt_of_le (by positivity) hu_ge
  have hu_le_074 : (u : ℝ) ≤ (74 / 100 : ℝ) * θ := by
    have h1 : θ / Real.sqrt 2 < θ / (1414 / 1000) :=
      div_lt_div_of_pos_left (by linarith) (by norm_num) hsqrt2_gt
    linarith
  have h074_lt_2u : (74 / 100 : ℝ) * θ < 2 * (u : ℝ) := by
    have h1 : θ ≤ Real.sqrt 2 * (u : ℝ) := by rwa [div_le_iff₀ hsqrt2_pos, mul_comm] at hu_ge
    nlinarith [h1, hsqrt2_lt, hu_pos]
  have h2u_lt_halfq : 2 * (u : ℝ) < (q : ℝ) / 2 := by
    nlinarith [hu_le_074, hθq, hθ31]
  have hbal : ∀ j : Fin m, |(w j : ℝ)| < (q : ℝ) / 2 := by
    intro j; dsimp only [w]
    split_ifs
    · rw [abs_of_pos hu_pos]; linarith
    · simp only [Int.cast_zero, abs_zero]; positivity
  have hnorm : θ ≤ l2Norm w := by
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have hne : j0 ≠ j1 := by intro h; have : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    have hsq : 2 * (u : ℝ) ^ 2 ≤ sqNorm w := by
      have hsub : ({j0, j1} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (w j : ℝ))
      rw [Finset.sum_pair hne] at hsum
      have hw0 : (w j0 : ℝ) ^ 2 = (u : ℝ) ^ 2 := by simp [w, j0]
      have hw1 : (w j1 : ℝ) ^ 2 = (u : ℝ) ^ 2 := by simp [w, j1]
      rw [hw0, hw1] at hsum
      unfold sqNorm
      linarith
    have hθsq : θ ^ 2 ≤ 2 * (u : ℝ) ^ 2 := by
      have h1 : θ ≤ Real.sqrt 2 * (u : ℝ) := by rwa [div_le_iff₀ hsqrt2_pos, mul_comm] at hu_ge
      have h2 : θ ^ 2 ≤ (Real.sqrt 2 * (u : ℝ)) ^ 2 := by nlinarith [h1, hθ31]
      rw [mul_pow, Real.sq_sqrt (by norm_num)] at h2
      exact h2
    rw [l2Norm, Real.le_sqrt (by linarith) (sqNorm_nonneg w)]
    linarith
  have hprob : μ.real {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ (74 / 100 : ℝ) * θ} =
      (7 / 8 : ℝ) ^ 256 := by
    let S : Set ℤ := {z | |(centeredMod q z : ℝ)| ≤ (74 / 100 : ℝ) * θ}
    change μ.real {ω | ∀ i : Fin 256, projCoord J w i ω ∈ S} = (7 / 8 : ℝ) ^ 256
    refine hJ.prob_all_rows_mem w S fun i => ?_
    let j0 : Fin m := ⟨0, by omega⟩
    let j1 : Fin m := ⟨1, by omega⟩
    have hne : j0 ≠ j1 := by
      intro h
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    let X₁ : Ω → ℝ := fun ω => ((J ω i j0 : ℤ) : ℝ)
    let X₂ : Ω → ℝ := fun ω => ((J ω i j1 : ℤ) : ℝ)
    have hInd12 : IndepFun X₁ X₂ μ := by
      have hp : (i, j0) ≠ (i, j1) := fun h => hne (congrArg Prod.snd h)
      exact hJ.indep.indepFun hp
    have hsum_eq : ∀ ω, ((projCoord J w i ω : ℤ) : ℝ) = (u : ℝ) * (X₁ ω + X₂ ω) := by
      intro ω
      have hdot : projCoord J w i ω = J ω i j0 * u + J ω i j1 * u := by
        simp only [projCoord, proj, Matrix.mulVec, dotProduct]
        have hsub : ∑ j : Fin m, J ω i j * w j = ∑ j ∈ ({j0, j1} : Finset (Fin m)), J ω i j * w j := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          have hnot : ¬(j.1 < 2) := by
            intro hlt
            apply hj
            simp only [Finset.mem_insert, Finset.mem_singleton]
            by_cases h0 : j.1 = 0
            · left; exact Fin.ext h0
            · right; exact Fin.ext (show j.1 = 1 by omega)
          have hwj : w j = 0 := if_neg hnot
          rw [hwj, mul_zero]
        rw [hsub, Finset.sum_pair hne]
        simp [w, j0, j1]
      rw [hdot]; push_cast; dsimp [X₁, X₂]; ring
    have hev_ae : ({ω | projCoord J w i ω ∈ S} : Set Ω) =ᵐ[μ] {ω | |X₁ ω + X₂ ω| ≤ 1} := by
      filter_upwards [(hJ.entry (i, j0)).mem, (hJ.entry (i, j1)).mem] with ω hω0 hω1
      apply propext
      change |(centeredMod q (projCoord J w i ω) : ℝ)| ≤ (74 / 100 : ℝ) * θ ↔ |X₁ ω + X₂ ω| ≤ 1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hω0 hω1
      have hbound : |((projCoord J w i ω : ℤ) : ℝ)| < (q : ℝ) / 2 := by
        rw [hsum_eq ω, abs_mul, abs_of_pos hu_pos]
        have hle2 : |X₁ ω + X₂ ω| ≤ 2 := by
          rcases hω0 with h0 | h0 | h0 <;> rcases hω1 with h1 | h1 | h1 <;>
            simp [X₁, X₂, h0, h1] <;> norm_num
        nlinarith [hle2, h2u_lt_halfq, hu_pos]
      rw [KaneNelson.centeredMod_eq_self_of_abs_lt hq hbound, hsum_eq ω, abs_mul, abs_of_pos hu_pos]
      rcases hω0 with h0 | h0 | h0 <;> rcases hω1 with h1 | h1 | h1 <;>
        simp only [X₁, X₂, h0, h1] <;> constructor <;> intro h <;>
        (try norm_num at h) <;> (try norm_num) <;> try linarith
    rw [measureReal_def, measure_congr hev_ae, ← measureReal_def]
    exact orthus_two_sparse_perRow (hJ.entry (i, j0)) (hJ.entry (i, j1)) hInd12
  exact ⟨hbal, hnorm, hprob, orthus_two_sparse_violation⟩

/-! ### 4. Theorem 3.2 (Impossibility for 256-row dense ℓ∞ projections at `γ ≥ 1/2`) -/

/-- Exact arithmetic check: `(91 / 128)^256 > 2^{-127}`. -/
theorem four_sparse_violation_127 : (2 : ℝ) ^ (-(127 : ℤ)) < (91 / 128 : ℝ) ^ 256 := by
  norm_num

/-- **Theorem 3.2 (Impossibility for 256-row dense ℓ∞ projections, 0 axioms).**
For any `IsChiMatrix J μ` with 256 rows and width `m ≥ 4`, any `2 ≤ q`, any `0 < θ ≤ q / 8`,
and any `γ > 0` with `⌈θ / 2⌉ ≤ γ * θ`, the 4-sparse witness `w = (u, u, u, u, 0, …, 0)`
(`u = ⌈θ / 2⌉`) is balanced mod `q` (`∀ j, |wⱼ| ≤ q / 2`), satisfies `‖w‖₂ ≥ θ`, and passes all
256 rows with probability at least `(91 / 128)^256 > 2^{-127}`. -/
theorem dense_linf_256_impossible {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m q : ℕ} (hm : 4 ≤ m) (hq2 : 2 ≤ q)
    {J : Ω → Matrix (Fin 256) (Fin m) ℤ} (hJ : IsChiMatrix J μ)
    {θ γ : ℝ} (hθ : 0 < θ) (hθq : θ ≤ (q : ℝ) / 8)
    (hγu : (Int.ceil (θ / 2) : ℝ) ≤ γ * θ) :
    let u : ℤ := Int.ceil (θ / 2)
    let w : Fin m → ℤ := fun j => if j.1 < 4 then u else 0
    (∀ j : Fin m, |(w j : ℝ)| ≤ (q : ℝ) / 2) ∧
    θ ≤ l2Norm w ∧
    (91 / 128 : ℝ) ^ 256 ≤
      μ.real {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ γ * θ} ∧
    (2 : ℝ) ^ (-(127 : ℤ)) < (91 / 128 : ℝ) ^ 256 := by
  intro u w
  have hq : 0 < q := by omega
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hu_ge : θ / 2 ≤ (u : ℝ) := Int.le_ceil _
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu_le_halfq : (u : ℝ) ≤ (q : ℝ) / 2 := by
    have hu_lt : (u : ℝ) < θ / 2 + 1 := Int.ceil_lt_add_one _
    by_cases hq3 : 3 ≤ q
    · have hq3r : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    · have hqeq : q = 2 := by omega
      subst hqeq
      have hhalf : θ / 2 ≤ ((1 : ℤ) : ℝ) := by norm_num at hθq ⊢; linarith
      have hu1 : u ≤ 1 := Int.ceil_le.mpr hhalf
      have : (u : ℝ) ≤ 1 := by exact_mod_cast hu1
      norm_num; linarith
  have hbal : ∀ j : Fin m, |(w j : ℝ)| ≤ (q : ℝ) / 2 := by
    intro j; dsimp only [w]
    split_ifs
    · rw [abs_of_pos hu_pos]; exact hu_le_halfq
    · simp only [Int.cast_zero, abs_zero]; positivity
  have hnorm : θ ≤ l2Norm w := by
    let idx : Fin 4 → Fin m := fun k => ⟨k.1, by omega⟩
    have hinj : Function.Injective idx := fun a b h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
    have hsq : 4 * (u : ℝ) ^ 2 ≤ sqNorm w := by
      have hsub : Finset.univ.image idx ⊆ (Finset.univ : Finset (Fin m)) := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => sq_nonneg (w j : ℝ))
      rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hsum
      have hfour : ∑ k : Fin 4, (w (idx k) : ℝ) ^ 2 = 4 * (u : ℝ) ^ 2 := by
        have hterm : ∀ k : Fin 4, (w (idx k) : ℝ) ^ 2 = (u : ℝ) ^ 2 := fun k => by
          simp [w, idx, k.2]
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num
      rw [hfour] at hsum
      exact hsum
    rw [l2Norm, Real.le_sqrt hθ.le (sqNorm_nonneg w)]
    nlinarith [hu_ge, hθ, hsq]
  have hprob : (91 / 128 : ℝ) ^ 256 ≤
      μ.real {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ γ * θ} := by
    let idx : Fin 4 → Fin m := fun k => ⟨k.1, by omega⟩
    have hinj : Function.Injective idx := fun a b h => Fin.ext (by simpa [idx] using congrArg Fin.val h)
    let S_good : Set ℤ := {z | |z| ≤ u}
    let S_pass : Set ℤ := {z | |(centeredMod q z : ℝ)| ≤ γ * θ}
    have hsub_S : S_good ⊆ S_pass := by
      intro z hz
      simp only [S_good, S_pass, Set.mem_setOf_eq] at hz ⊢
      have hz_real : |(z : ℝ)| ≤ (u : ℝ) := by exact_mod_cast hz
      exact (KaneNelson.abs_centeredMod_le_abs hq z).trans (hz_real.trans hγu)
    have hsub_ev : {ω | ∀ i : Fin 256, projCoord J w i ω ∈ S_good} ⊆
        {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ γ * θ} :=
      fun ω hω i => hsub_S (hω i)
    have hgood_eq : μ.real {ω | ∀ i : Fin 256, projCoord J w i ω ∈ S_good} = (91 / 128 : ℝ) ^ 256 := by
      refine hJ.prob_all_rows_mem w S_good fun i => ?_
      let X : Fin 4 → Ω → ℝ := fun k ω => ((J ω i (idx k) : ℤ) : ℝ)
      have hX_chi : ∀ k : Fin 4, IsChiEntry (X k) μ := fun k => hJ.entry (i, idx k)
      have hX_ind : iIndepFun X μ := by
        have hg : Function.Injective (fun k : Fin 4 => (i, idx k)) :=
          fun a b h => hinj (congrArg Prod.snd h)
        simpa [X] using hJ.indep.precomp hg
      have hdot_eq : ∀ ω, ((projCoord J w i ω : ℤ) : ℝ) = (u : ℝ) * ∑ k : Fin 4, X k ω := by
        intro ω
        have hdot : projCoord J w i ω = ∑ k : Fin 4, J ω i (idx k) * u := by
          simp only [projCoord, proj, Matrix.mulVec, dotProduct]
          have hsub : ∑ j : Fin m, J ω i j * w j =
              ∑ j ∈ Finset.univ.image idx, J ω i j * w j := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hnot : ¬(j.1 < 4) := by
              intro hlt
              apply hj
              exact Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
            simp [w, hnot]
          rw [hsub, Finset.sum_image (fun a _ b _ h => hinj h)]
          refine Finset.sum_congr rfl fun k _ => by simp [w, idx, k.2]
        rw [hdot]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by dsimp [X]; ring
      have hev : {ω | projCoord J w i ω ∈ S_good} = {ω | |∑ k : Fin 4, X k ω| ≤ 1} := by
        ext ω
        simp only [S_good, Set.mem_setOf_eq]
        constructor
        · intro hz
          have h1 : |((projCoord J w i ω : ℤ) : ℝ)| ≤ (u : ℝ) := by exact_mod_cast hz
          rw [hdot_eq ω, abs_mul, abs_of_pos hu_pos] at h1
          nlinarith [hu_pos]
        · intro hsum
          have h1 : |((projCoord J w i ω : ℤ) : ℝ)| ≤ (u : ℝ) := by
            rw [hdot_eq ω, abs_mul, abs_of_pos hu_pos]
            nlinarith [hu_pos]
          exact_mod_cast h1
      rw [hev]
      exact dense_four_sparse_perRow hX_chi hX_ind
    calc (91 / 128 : ℝ) ^ 256
        = μ.real {ω | ∀ i : Fin 256, projCoord J w i ω ∈ S_good} := hgood_eq.symm
      _ ≤ μ.real {ω | ∀ i : Fin 256, |(centeredMod q ((proj J w) ω i) : ℝ)| ≤ γ * θ} :=
          measureReal_mono hsub_ev
  exact ⟨hbal, hnorm, hprob, four_sparse_violation_127⟩

end Talon
