/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.
-/
import Talon.RoKoko
import Talon.Regime
import Talon.Analytic.BerryEsseen
import Talon.AsymptoticJL

/-!
# Conjecture 1 — asymptotic JL scaling (research / conjectured)

**Stability: research / conjectured.** RoKoko Conjecture 1, the OPEN target.

The statement is made **non-vacuous**: it asserts a parameter *schedule* `κ ↦ (n κ, α κ, β κ, b κ)`
that (i) actually *achieves* the ring-JL guarantee (Lemma 5 (I)+(II), via `AchievesJL`) at each
failure level `κ`, AND (ii) scales as `n κ = Θ(log(1/κ))`, `α κ, β κ, b κ = Θ(√log(1/κ))`. (A bare
"functions with these growth rates exist" — the original skeleton — is trivially true and says
nothing; the content is the *coupling* of the rates to the JL guarantee.)

`conjecture1_of_jlScaling` then proves the conjecture from `JLScalingHyp`: the existence of such a
schedule with *explicit* (pointwise) rate constants. The proved content is the Landau packaging
(pointwise `∀κ∈(0,1)` bounds ↦ `Θ` as `κ → 0⁺`). The residual — discharging `JLScalingHyp` — is the
genuinely conjectural part: it reduces to Pillar 1 (norm-preservation scaling, derivable via N1 +
sub-exponential Bernstein) and Pillar 2 (mod-q scaling, whose Case 3 needs `BerryEsseenHyp` with the
per-row constant `p(α,β) < 1` held uniform across the regime — the one place RoKoko itself hedges).

This is in the `Talon.Research` library: built in CI, **not** pulled in by `import Talon`.
-/

open MeasureTheory ProbabilityTheory Matrix Filter Topology

namespace Talon.Research

/-- `P` achieves the ring-JL guarantee at failure level `κ` and modulus `q`: both Lemma 5 (I)
(norm preservation, `normRatio ∈ [α, β]`) and Lemma 5 (II) (mod-`q` soundness) hold with the
parameters `P`, each except with probability `κ`. This is the per-`P` body underlying the
existential targets `Lemma5_NormPreservation` / `Lemma5_ModqSoundness`. -/
def AchievesJL (P : Params) (κ : ℝ) (q : ℕ) : Prop :=
  (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
      (J : Ω → Matrix (Fin P.n) (Fin m) ℤ), IsChiMatrix J μ → ∀ w : Fin m → ℤ, w ≠ 0 →
        μ.real {ω | normRatio J w ω ∉ Set.Icc P.α P.β} ≤ κ)
  ∧ (∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {m : ℕ}
      (J : Ω → Matrix (Fin P.n) (Fin m) ℤ), IsChiMatrix J μ →
        ∀ (w : Fin m → ℤ) (θ : ℝ), 0 < θ → θ ≤ q / P.b →
          (∀ j, (w j : ℝ) ∈ Set.Icc (-(q : ℝ) / 2) ((q : ℝ) / 2)) → θ ≤ l2Norm w →
            μ.real {ω | projModL2Norm J w q ω ≤ P.α * θ} ≤ κ)

/-- **Conjecture 1 (asymptotic Johnson–Lindenstrauss scaling), non-vacuous form.**
There is a schedule `κ ↦ (n κ, α κ, β κ, b κ)` of Lemma 5 parameters that achieves the JL guarantee
at every `κ ∈ (0,1)` AND scales as `n κ = Θ(log(1/κ))`, `α κ, β κ, b κ = Θ(√log(1/κ))` as `κ → 0⁺`. -/
def Conjecture1_Statement (q : ℕ) : Prop :=
  ∃ (n : ℝ → ℕ) (α β b : ℝ → ℝ),
    (∀ κ : ℝ, 0 < κ → κ < 1 → AchievesJL ⟨n κ, α κ, β κ, b κ⟩ κ q) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      c₁ * Real.log (1 / κ) ≤ (n κ : ℝ) ∧ (n κ : ℝ) ≤ c₂ * Real.log (1 / κ)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      c₁ * Real.sqrt (Real.log (1 / κ)) ≤ α κ ∧ α κ ≤ c₂ * Real.sqrt (Real.log (1 / κ))) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      c₁ * Real.sqrt (Real.log (1 / κ)) ≤ β κ ∧ β κ ≤ c₂ * Real.sqrt (Real.log (1 / κ))) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᶠ κ in 𝓝[>] (0 : ℝ),
      c₁ * Real.sqrt (Real.log (1 / κ)) ≤ b κ ∧ b κ ≤ c₂ * Real.sqrt (Real.log (1 / κ)))

/-- **`JLScalingHyp` — the sharp scaling premise (the conjecture's load-bearing content).**
There is a schedule achieving the JL guarantee at every `κ ∈ (0,1)`, with *explicit* (pointwise)
`Θ` rate bounds: `n κ ∈ [c₁ log(1/κ), c₂ log(1/κ)]` and `α κ, β κ, b κ ∈ [d₁ √log(1/κ), d₂ √log(1/κ)]`.

Discharging this is the residual conjectural work: it reduces to N1 + sub-exponential Bernstein
(Pillar 1, derivable) and N2 with `Talon.Analytic.BerryEsseenHyp` + the uniform `p(α,β) < 1` claim
(Pillar 2 / Case 3 — the genuinely open nub). `conjecture1_of_jlScaling` proves the conjecture from
it. -/
def JLScalingHyp (q : ℕ) : Prop :=
  ∃ (n : ℝ → ℕ) (α β b : ℝ → ℝ) (c₁ c₂ d₁ d₂ : ℝ),
    0 < c₁ ∧ 0 < c₂ ∧ 0 < d₁ ∧ 0 < d₂ ∧
    (∀ κ : ℝ, 0 < κ → κ < 1 → AchievesJL ⟨n κ, α κ, β κ, b κ⟩ κ q) ∧
    (∀ κ : ℝ, 0 < κ → κ < 1 →
      (c₁ * Real.log (1 / κ) ≤ (n κ : ℝ) ∧ (n κ : ℝ) ≤ c₂ * Real.log (1 / κ)) ∧
      (d₁ * Real.sqrt (Real.log (1 / κ)) ≤ α κ ∧ α κ ≤ d₂ * Real.sqrt (Real.log (1 / κ))) ∧
      (d₁ * Real.sqrt (Real.log (1 / κ)) ≤ β κ ∧ β κ ≤ d₂ * Real.sqrt (Real.log (1 / κ))) ∧
      (d₁ * Real.sqrt (Real.log (1 / κ)) ≤ b κ ∧ b κ ≤ d₂ * Real.sqrt (Real.log (1 / κ))))

/-- The interval `(0,1)` is a right-neighbourhood of `0`, so pointwise facts on `(0,1)` hold
eventually as `κ → 0⁺`. -/
theorem Ioo_zero_one_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
  Ioo_mem_nhdsGT_of_mem ⟨le_refl 0, one_pos⟩

/-- **Conjecture 1 reduced to the scaling premise (PROVEN reduction).** Given a schedule achieving
the JL guarantee with explicit pointwise `Θ` rates (`JLScalingHyp`), the conjecture holds: bundle
the schedule and convert the pointwise rate bounds on `(0,1)` to `Θ` statements as `κ → 0⁺`. The
analytic substance is isolated in `JLScalingHyp` (→ `BerryEsseenHyp` + Bernstein scaling); this
theorem is the Landau packaging. -/
theorem conjecture1_of_jlScaling {q : ℕ} (h : JLScalingHyp q) : Conjecture1_Statement q := by
  obtain ⟨n, α, β, b, c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, hJL, hrate⟩ := h
  refine ⟨n, α, β, b, hJL, ⟨c₁, c₂, hc₁, hc₂, ?_⟩, ⟨d₁, d₂, hd₁, hd₂, ?_⟩,
    ⟨d₁, d₂, hd₁, hd₂, ?_⟩, ⟨d₁, d₂, hd₁, hd₂, ?_⟩⟩
  · exact eventually_of_mem Ioo_zero_one_mem fun κ hκ => (hrate κ hκ.1 hκ.2).1
  · exact eventually_of_mem Ioo_zero_one_mem fun κ hκ => (hrate κ hκ.1 hκ.2).2.1
  · exact eventually_of_mem Ioo_zero_one_mem fun κ hκ => (hrate κ hκ.1 hκ.2).2.2.1
  · exact eventually_of_mem Ioo_zero_one_mem fun κ hκ => (hrate κ hκ.1 hκ.2).2.2.2

/-- **Unconditional 0-axiom proof of RoKoko Conjecture 1 (`Conjecture1_Statement q`) for every `q > 0`.**
Discharges the non-vacuous asymptotic scaling conjecture completely without Berry–Esseen or any
central-limit heuristic, via Markov row localization + Fejér harmonic analysis (`Talon.Asymptotic.asymptotic_dense_jl`). -/
theorem conjecture1_proved (q : ℕ) (hq : 0 < q) : Conjecture1_Statement q := by
  let n : ℝ → ℕ := fun κ => max 8 (Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))))
  let α : ℝ → ℝ := fun κ => Real.sqrt (n κ : ℝ) / 4
  let β : ℝ → ℝ := fun κ => 2 * Real.sqrt (n κ : ℝ)
  let b : ℝ → ℝ := fun κ => 64 * Real.sqrt (n κ : ℝ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hIoo_half : Set.Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT_of_mem ⟨le_refl 0, by norm_num⟩
  -- Pointwise tight bounds on `κ ∈ (0, 1/2)`:
  -- `(8 / log 2) * log(1/κ) ≤ n κ ≤ (9 / log 2) * log(1/κ)`.
  have hn_bounds : ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      (8 / Real.log 2) * Real.log (1 / κ) ≤ (n κ : ℝ) ∧
      (n κ : ℝ) ≤ (9 / Real.log 2) * Real.log (1 / κ) := by
    intro κ hκ
    have hκ0 : 0 < κ := hκ.1
    have hκhalf : κ < 1 / 2 := hκ.2
    have hinv_gt2 : 2 < 1 / κ := (lt_div_iff₀ hκ0).mpr (by linarith)
    have hlog_gt : Real.log 2 < Real.log (1 / κ) := Real.log_lt_log (by norm_num) hinv_gt2
    have hratio_gt1 : 1 < Real.log (1 / κ) / Real.log 2 := (one_lt_div hlog2_pos).mpr hlog_gt
    have hx_gt8 : 8 < 8 * (Real.log (1 / κ) / Real.log 2) := by linarith
    have hceil_nn : 0 ≤ Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) :=
      Int.ceil_nonneg (by positivity)
    have hceil_cast : ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) =
        (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hceil_nn
    have hlo : (8 / Real.log 2) * Real.log (1 / κ) ≤ (n κ : ℝ) := by
      have h1 : 8 * (Real.log (1 / κ) / Real.log 2) ≤ (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) : ℝ) :=
        Int.le_ceil _
      have h2 : ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) ≤ (n κ : ℝ) := by
        exact_mod_cast le_max_right 8 _
      have h3 : (8 / Real.log 2) * Real.log (1 / κ) = 8 * (Real.log (1 / κ) / Real.log 2) := by ring
      linarith
    have hhi : (n κ : ℝ) ≤ (9 / Real.log 2) * Real.log (1 / κ) := by
      have h1 : (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2)) : ℝ) <
          8 * (Real.log (1 / κ) / Real.log 2) + 1 := Int.ceil_lt_add_one _
      have hmax_le : (n κ : ℝ) ≤ max (8 : ℝ) ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) := by
        dsimp only [n]; rw [Nat.cast_max]; norm_num
      have hboth : max (8 : ℝ) ((Int.toNat (Int.ceil (8 * (Real.log (1 / κ) / Real.log 2))) : ℕ) : ℝ) ≤
          (9 / Real.log 2) * Real.log (1 / κ) := by
        rw [hceil_cast]
        refine max_le ?_ ?_
        · have : (8 : ℝ) < 8 * (Real.log (1 / κ) / Real.log 2) := hx_gt8
          have h9 : 8 * (Real.log (1 / κ) / Real.log 2) ≤ (9 / Real.log 2) * Real.log (1 / κ) := by
            have : (9 / Real.log 2) * Real.log (1 / κ) - 8 * (Real.log (1 / κ) / Real.log 2) =
                Real.log (1 / κ) / Real.log 2 := by ring
            linarith [hratio_gt1]
          linarith
        · have h9 : (9 / Real.log 2) * Real.log (1 / κ) =
              8 * (Real.log (1 / κ) / Real.log 2) + Real.log (1 / κ) / Real.log 2 := by ring
          linarith [h1, hratio_gt1, h9]
      exact hmax_le.trans hboth
    exact ⟨hlo, hhi⟩
  have hsqrt_bounds : ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      Real.sqrt (8 / Real.log 2) * Real.sqrt (Real.log (1 / κ)) ≤ Real.sqrt (n κ : ℝ) ∧
      Real.sqrt (n κ : ℝ) ≤ Real.sqrt (9 / Real.log 2) * Real.sqrt (Real.log (1 / κ)) := by
    intro κ hκ
    have hb := hn_bounds κ hκ
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    exact ⟨Real.sqrt_le_sqrt hb.1, Real.sqrt_le_sqrt hb.2⟩
  refine ⟨n, α, β, b, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ hκ0 hκ1
    refine ⟨?_, ?_⟩
    · intro Ω _ μ _ m J hJ w hw
      exact (Talon.Asymptotic.asymptotic_dense_jl hq hκ0 hκ1 J hJ).1 w hw
    · intro Ω _ μ _ m J hJ w θ hθ hθq hw_bal hwθ
      exact (Talon.Asymptotic.asymptotic_dense_jl hq hκ0 hκ1 J hJ).2 w θ hθ hθq hw_bal hwθ
  · exact ⟨8 / Real.log 2, 9 / Real.log 2, by positivity, by positivity,
      eventually_of_mem hIoo_half hn_bounds⟩
  · refine ⟨Real.sqrt (8 / Real.log 2) / 4, Real.sqrt (9 / Real.log 2) / 4, by positivity, by positivity,
      eventually_of_mem hIoo_half fun κ hκ => ?_⟩
    have hs := hsqrt_bounds κ hκ
    dsimp only [α]; constructor <;> linarith
  · refine ⟨2 * Real.sqrt (8 / Real.log 2), 2 * Real.sqrt (9 / Real.log 2), by positivity, by positivity,
      eventually_of_mem hIoo_half fun κ hκ => ?_⟩
    have hs := hsqrt_bounds κ hκ
    dsimp only [β]; constructor <;> linarith
  · refine ⟨64 * Real.sqrt (8 / Real.log 2), 64 * Real.sqrt (9 / Real.log 2), by positivity, by positivity,
      eventually_of_mem hIoo_half fun κ hκ => ?_⟩
    have hs := hsqrt_bounds κ hκ
    dsimp only [b]; constructor <;> linarith

/-- Legacy regime tag for Conjecture 1 (preserved for API compatibility; the conjecture itself is
now unconditionally proved with 0 axioms by `conjecture1_proved`). -/
def conjecture1Regime : Talon.JLRegime := Talon.JLRegime.conjectured

end Talon.Research
