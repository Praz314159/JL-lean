/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Mathlib.Probability.Independence.Basic
import Talon.Defs
import Talon.Case3

/-!
# Block-independence of product-indexed `iIndepFun` families (PROVED, 0 axioms)

Mathlib v4.31.0 provides `iIndepFun.indepFun_finset₀` for two disjoint finsets, but does not
directly package block-grouping for a product-indexed family `f : α × β → Ω → γ` (`[Fintype β]`).

This file proves the general block-independence theorem `iIndepFun_blocks` by induction over
`S : Finset α`, and derives the two concrete instances needed across `talon-lean`:

* `IsChiMatrix.iIndepFun_row` / `IsChiMatrix.iIndepFun_projCoord`: the `n` rows (and `n` projected
  coordinates `i ↦ (Jw)ᵢ`) of any `IsChiMatrix J μ` are jointly independent — discharging the
  `hRowIndep` structural premise of `Talon/Case3.lean` and `Talon/Case3Fourier.lean`.
* `iIndepFun_blocks_comp`: composing each block with an arbitrary measurable function preserves
  joint independence (used for `s` independent Kane–Nelson blocks in `Talon/KaneNelson.lean`).
-/

open MeasureTheory ProbabilityTheory Finset

namespace Talon.Analytic

/-- **General block-independence for product-indexed `iIndepFun` families.**
If `f : α × β → Ω → γ` is jointly independent (`iIndepFun f μ`) and each coordinate is
a.e.-measurable (`AEMeasurable`), with `[Fintype β]`, then the block-grouped family
`F : α → Ω → (β → γ)`, `F i ω j := f (i, j) ω`, is jointly independent (`iIndepFun F μ`). -/
theorem iIndepFun_blocks {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    [Fintype β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : α × β → Ω → γ} (hIndep : iIndepFun f μ) (hf : ∀ p, AEMeasurable (f p) μ) :
    iIndepFun (fun i : α => fun ω (j : β) => f (i, j) ω) μ := by
  classical
  let F : α → Ω → (β → γ) := fun i ω j => f (i, j) ω
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S t ht
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a T ha ih =>
    -- Split `{a} × univ` and `T ×ˢ univ`: disjoint finsets in `α × β`.
    let U : Finset (α × β) := ({a} : Finset α) ×ˢ (Finset.univ : Finset β)
    let V : Finset (α × β) := T ×ˢ (Finset.univ : Finset β)
    have hdisj : Disjoint U V := by
      rw [Finset.disjoint_left]
      intro p hpU hpV
      simp only [U, V, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true] at hpU hpV
      exact ha (hpU ▸ hpV)
    have hUV : IndepFun (fun ω (p : U) => f p ω) (fun ω (p : V) => f p ω) μ :=
      hIndep.indepFun_finset₀ U V hdisj hf
    -- Extract `F a` from the `U`-tuple and `(F i)_{i ∈ T}` from the `V`-tuple via measurable maps.
    let gU : (U → γ) → (β → γ) := fun u j =>
      u ⟨(a, j), Finset.mem_product.mpr ⟨Finset.mem_singleton_self a, Finset.mem_univ j⟩⟩
    have hgU : Measurable gU :=
      measurable_pi_lambda _ fun j => measurable_pi_apply _
    let gV : (V → γ) → (T → β → γ) := fun v i j =>
      v ⟨(i.1, j), Finset.mem_product.mpr ⟨i.2, Finset.mem_univ j⟩⟩
    have hgV : Measurable gV :=
      measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => measurable_pi_apply _
    have hInd_aT : IndepFun (F a) (fun ω (i : T) => F i.1 ω) μ := by
      have hcomp := hUV.comp hgU hgV
      simpa [Function.comp_def, gU, gV, F] using hcomp
    -- Rewrite the `T`-intersection as a preimage of a measurable set under `ω ↦ (F i ω)_{i ∈ T}`.
    let A : Set (T → β → γ) := Set.univ.pi fun i : T => t i.1
    have hA_meas : MeasurableSet A :=
      MeasurableSet.univ_pi fun i : T => ht i.1 (Finset.mem_insert_of_mem i.2)
    have hA_pre : (fun ω (i : T) => F i.1 ω) ⁻¹' A = ⋂ i ∈ T, F i ⁻¹' t i := by
      ext ω
      simp only [A, Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter, Subtype.forall]
    have hInter_insert : (⋂ i ∈ insert a T, F i ⁻¹' t i) =
        F a ⁻¹' t a ∩ (⋂ i ∈ T, F i ⁻¹' t i) := by
      ext ω
      simp only [Set.mem_iInter, Finset.mem_insert, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro h
        exact ⟨h a (Or.inl rfl), fun i hi => h i (Or.inr hi)⟩
      · rintro ⟨ha', hT'⟩ i (rfl | hi)
        · exact ha'
        · exact hT' i hi
    rw [hInter_insert, ← hA_pre,
      hInd_aT.measure_inter_preimage_eq_mul _ _ (ht a (Finset.mem_insert_self a T)) hA_meas,
      hA_pre, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi)), Finset.prod_insert ha]

/-- Composing each block of a product-indexed independent family with a measurable function
preserves joint independence. -/
theorem iIndepFun_blocks_comp {Ω α β γ δ : Type*} [MeasurableSpace Ω] [MeasurableSpace γ]
    [MeasurableSpace δ] [Fintype β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : α × β → Ω → γ} (hIndep : iIndepFun f μ) (hf : ∀ p, AEMeasurable (f p) μ)
    (g : α → (β → γ) → δ) (hg : ∀ i, Measurable (g i)) :
    iIndepFun (fun i : α => fun ω => g i (fun j : β => f (i, j) ω)) μ :=
  (iIndepFun_blocks hIndep hf).comp g hg

end Talon.Analytic

namespace Talon

/-- **Row independence for `IsChiMatrix` (discharges `hRowIndep` everywhere!).**
The `n` projected coordinates `i ↦ projCoord J w i` (i.e. `(Jw)ᵢ = ∑ⱼ Jᵢⱼ wⱼ`) of any
`IsChiMatrix J μ` are jointly independent — with **no** extra measurability or independence
assumptions beyond `IsChiMatrix J μ`. -/
theorem IsChiMatrix.iIndepFun_projCoord {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m : ℕ} {J : Ω → Matrix (Fin n) (Fin m) ℤ}
    (hJ : IsChiMatrix J μ) (w : Fin m → ℤ) :
    iIndepFun (fun i : Fin n => projCoord J w i) μ := by
  -- First, block-group the real-cast entries `p ↦ (J ω p.1 p.2 : ℝ)` by row `i : Fin n`.
  have hRowReal : iIndepFun (fun i : Fin n => fun ω (j : Fin m) => ((J ω i j : ℤ) : ℝ)) μ :=
    Analytic.iIndepFun_blocks hJ.indep (fun p => (hJ.entry p).aemeasurable)
  -- The real dot product `r ↦ ∑ j, r j * w j` is measurable on `Fin m → ℝ`.
  -- Map `ℝ → ℤ` via `Int.floor` (which is exact on integer values: `⌊((z : ℤ) : ℝ)⌋ = z`!),
  -- so we recover the exact `ℤ`-valued `projCoord J w i` measurably!
  have hfloorMeas : Measurable (Int.floor : ℝ → ℤ) := by
    intro s _
    have hpre : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ z ∈ s, Set.Ico (z : ℝ) ((z : ℝ) + 1) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_Ico]
      exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, Int.lt_floor_add_one x⟩,
        fun ⟨z, hzs, hlo, hhi⟩ => by rwa [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩]⟩
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico
  let rowDotInt : (Fin m → ℝ) → ℤ := fun r => ⌊∑ j : Fin m, r j * ((w j : ℤ) : ℝ)⌋
  have hrowDotMeas : Measurable rowDotInt :=
    hfloorMeas.comp
      (Finset.measurable_sum Finset.univ fun j _ =>
        (measurable_pi_apply (a := j) (X := fun _ : Fin m => ℝ)).mul_const ((w j : ℤ) : ℝ))
  have hcomp := hRowReal.comp (fun _ => rowDotInt) (fun _ => hrowDotMeas)
  have heq : (fun i : Fin n => rowDotInt ∘ fun ω (j : Fin m) => ((J ω i j : ℤ) : ℝ)) =
      fun i : Fin n => projCoord J w i := by
    funext i ω
    simp only [Function.comp_def, rowDotInt, projCoord, proj, Matrix.mulVec, dotProduct]
    have hcast : ∑ j : Fin m, ((J ω i j : ℤ) : ℝ) * (w j : ℝ) =
        ((∑ j : Fin m, J ω i j * w j : ℤ) : ℝ) := by
      push_cast; rfl
    rw [hcast, Int.floor_intCast]
  rwa [heq] at hcomp

end Talon
