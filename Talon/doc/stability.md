# talon-lean — Stability Tiers

What downstream consumers should expect from each part of the tree. The library is at its
*foundation* stage: the model and the statement DAG are laid down (0 `sorry`, 0 `axiom`,
CI-enforced), and proving is just beginning. See [`paper-to-lean-map.md`](paper-to-lean-map.md) for
the full DAG and [`mathlib-audit.md`](mathlib-audit.md) for Mathlib coverage.

## Stable (safe to depend on)

- **Probability model & geometry** ([`Talon/Defs.lean`](../Defs.lean)): `IsChiEntry`, `IsChiMatrix`,
  `IsBin2Matrix`, `l2Norm`, `sqNorm`, `proj`, `normRatio`, `projModL2Norm`, `centeredMod`,
  `normInf`, `maskedProjModL2Norm` (bounds on `l2Norm`; squared internally via `l2Norm_sq`). These
  definitions are the public interface; signatures may still be refined (e.g. a future `JLSource`
  typeclass — see below) but the intended meaning is fixed.

## Proved (theorems, machine-checked)

- **ℓ₂/squared bridge** ([`Talon/Defs.lean`](../Defs.lean)): `sqNorm_nonneg`, `l2Norm_nonneg`,
  `l2Norm_sq : l2Norm v ^ 2 = sqNorm v`.
- **N3 `lemma6_structured`** ([`Talon/RoKoko.lean`](../RoKoko.lean)) — the Lemma 6 union bound: from the
  per-block norm-window hypothesis, the probability that *some* `(column, block)` pair violates the
  window is `≤ κ·r·blocks`. (The Pythagorean per-column concatenation, combining blocks into one
  column window, is still deferred to the full matrix version.)
- **N0 `n0_rowSubgaussian`** ([`Talon/RoKoko.lean`](../RoKoko.lean)) — each row inner product `⟨rᵢ,w⟩` is
  sub-Gaussian with parameter `‖w‖₂²`: reindex the entry independence to row `i`, scale by the
  witness coordinates (`iIndepFun.precomp`/`.comp`), apply Hoeffding's lemma per coordinate
  (`hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero`), and sum (`HasSubgaussianMGF.sum_of_iIndepFun`).
- **N1 `lemma5_norm_preservation`** ([`Talon/RoKoko.lean`](../RoKoko.lean)) — Pillar 1, RoKoko Lemma 5 (I).
  Proved **conditional on `SqNormConcentrationHyp`** (the GHL21 concentration, deferred derivable
  input): the norm window `[√a, √b]` is the `√·` image of the squared window `[a, b]`, via
  `normRatio_eq_sqrt` + `l2Norm_sq`. The `√·`/window/division bookkeeping is fully proved; only the
  analytic concentration is assumed. Also: bridge lemmas `sqNorm_pos`, `normRatio_eq_sqrt`.
- **N2 assembly `lemma5_modq_soundness`** ([`Talon/RoKoko.lean`](../RoKoko.lean)) — Lemma 5 (II) mod-q
  soundness, **conditional on `Case1Hyp`/`Case2Hyp`/`Case3Hyp`**. The proved content is BS23
  Appendix A's *case split*: the three geometric regimes (`‖w‖₂<q/10` / `‖w‖∞≥q/60` /
  `‖w‖₂≥q/10 ∧ ‖w‖∞<q/60`) are exhaustive, and since `w` is fixed the bad-event bound dispatches to
  the one applicable case (no union over regimes). Each `CaseᵢHyp` is the same body restricted to its
  regime; discharge paths: Case 1 → *truncated* norm preservation (`projModL2Norm² ≥` a `~13σ`-negligible
  truncated second-moment sum that concentrates by Bernstein — **not** N1 verbatim, which bounds the
  un-reduced `‖Jw‖₂`; BS23's "no dangerous wrap" is only the fixed-`κ` counterpart, a fixed `≈2⁻¹³⁰`);
  Case 2 → Chernoff lower-tail on a `≥½`-per-row count; Case 3 → `BerryEsseenHyp` + the `v`-construction
  (the irreducible core). Cases 1–2 need **no** new analytic input (Bernstein + Chernoff only), so
  Berry–Esseen is the lone analytic gap.
- **Case 3 structural core** ([`Talon/Case3.lean`](../Case3.lean)) — Layers 1a+1b of the Berry–Esseen
  case, fully proved with **no analytic input**: `abs_coord_le_of_l2Norm_le` /
  `projMod_short_subset_iInter` (a small ℓ₂ norm forces *every* coordinate small, so
  `{‖Jw mod q‖₂ ≤ c} ⊆ ⋂ᵢ {|centeredMod q (Jw)ᵢ| ≤ c}`); `iInter_row_prob_le` /
  `projMod_short_prob_le` (independent rows ⇒ the all-rows-short event has probability `≤ pⁿ`, the
  exact shape of `AntiConcentrationInterface`). The per-row bound `p` (Layers 2–3, Berry–Esseen) and
  row independence are the only remaining inputs; row independence (`hRowIndep : iIndepFun …`) is
  threaded as an explicit premise — it is **provable structural infrastructure** (block-independence
  of a product-indexed `iIndepFun` family, absent from Mathlib), *not* an analytic gap.
- **Case 3 per-row transfer** ([`Talon/Case3.lean`](../Case3.lean)) — Layers 2a–2d, the per-row bad
  probability, fully proved **taking the Berry–Esseen CDF output and the Gaussian small-ball as
  inputs** (`perRow_bound`): `μ{|⟨rᵢ,w⟩ mod q| ≤ c} ≤ (p₀ + 2δ) + 2e^{−(q−c)²/(2‖w‖₂²)}`. Pieces:
  χ-moment lemmas (`IsChiEntry.thirdMoment`/`scaled_*`, giving `L = ‖w‖∞`); the two-sided
  sub-Gaussian tail from N0 (`measureReal_abs_ge_le`/`rowInner_abs_ge_le`); the `Int.bmod`
  center/wrap dichotomy (`abs_le_or_ge_of_centeredMod_le`) and its measure-level split
  (`perRow_split`); and the lone Berry–Esseen application on the central interval
  (`central_interval_le`, with the integer/atom boundary sidestepped by a strictly-lower cut). **This
  is the constant accounting that was at issue** — the wrap goes to the sub-Gaussian tail, so exactly
  one BE application (`2δ`, not `4δ`) is used. Remaining for a complete `Case3Hyp`: apply
  `BerryEsseenHyp` over `supp w` to discharge the `hbe` input (χ-moment plumbing); the sub-vector +
  conditioning reduction (to land `v` in the small-ball window for `‖w‖₂ ≫ q`); and the constant
  chase `p₀ + 2δ + tiny < 1`.
- **Comb reduction (Fourier small-ball extremal core)**
  ([`Talon/Analytic/CombReduction.lean`](../Analytic/CombReduction.lean)) — the mixed-witness →
  all-equal-witness reduction behind the CLT-free (Fourier) route to per-row anti-concentration,
  fully proved with **no analytic input**: weighted AM–GM with norm weights
  (`prod_le_weightedSum_rpow`), convex-combination-vs-max (`weightedSum_le_sup'`), and the
  assembled `sum_mul_prod_le_sup'_comb` / `sum_mul_prod_le_sup'_comb_of_le` (any witness's
  nonneg-spectrum Fourier functional is dominated by the worst one-parameter "comb"
  `u ↦ ∑ₖ ĝ(k)·x(k,u)^(N²/u²)`). Pure finite real analysis (`Finset` sums + `rpow`); this is the
  *sparse-aware* extremal step that the Gaussian heuristic gets wrong (the heuristic per-row bound
  fails for sparse borderline witnesses — cf. the ℓ∞ modular JL of Orthus Thm 6). The cosine form
  (`sum_mul_prod_cos_sq_le`) instantiates `x k j = cos²(c k · v j)`, `w j = v j²`: any integer
  witness with `0 < |vⱼ| ≤ m`, `∑ vⱼ² ≥ N²` is dominated by the worst all-equal comb over
  `u ∈ [1, m]`. Remaining for a full Fourier per-row bound: the characteristic-function *product*
  formula over an independent row (needs `iIndepFun` product-of-integrals plumbing) and the Fejér
  majorant on `ℤ/qℤ`.
- **χ characteristic function** ([`Talon/Analytic/ChiCharFun.lean`](../Analytic/ChiCharFun.lean)) —
  `E[cos(t·χ)] = ½ + ½cos t = cos²(t/2)` (`IsChiEntry.integral_cos`/`integral_cos_eq_sq`),
  `E[sin(t·χ)] = 0` (`integral_sin`), and the load-bearing **nonnegativity**
  (`integral_cos_nonneg`), fully proved from the `IsChiEntry` structure fields alone: on the
  support `{-1,0,1}`, `cos(tχ) = 1 − (1−cos t)·χ²` and `sin(tχ) = χ·sin t` pointwise, so the
  moment fields pin the characteristic function exactly. Nonnegativity at every frequency is what
  makes the Fourier small-ball route uniform over the adversary's shift.
- **Fejér-kernel small-ball machinery**
  ([`Talon/Analytic/FejerSmallBall.lean`](../Analytic/FejerSmallBall.lean)) — completes the missing
  Fourier per-row infrastructure noted under `CombReduction`, fully proved with **0 analytic
  inputs**: the pure-real nonnegative Fejér kernel `fejerKernel L θ`, its exact cosine Fourier
  expansion (`fejerKernel_eq_cos_sum`), `2π`-periodicity on `centeredMod` (`fejerKernel_centeredMod`),
  the division-free lower bound near `0` (`fejerKernel_ge_of_centeredMod_le`), the Markov small-ball
  inequality (`measureReal_centeredMod_le_of_fejer`), the elementary cosine-Gaussian domination
  `cos θ ≤ exp(-θ²/2)` on `[-π/2, π/2]` (`cos_le_exp_neg_sq_div_two`), and the independent
  symmetric-sum characteristic-function product formula (`integral_cos_sin_sum_of_iIndepFun`).
- **Block independence of product-indexed `iIndepFun`**
  ([`Talon/Analytic/BlockIndep.lean`](../Analytic/BlockIndep.lean)) — proves general
  `iIndepFun_blocks` / `iIndepFun_blocks_comp` (grouping an `ι × κ`-indexed independent family into
  `ι`-indexed `κ → ℝ` rows via `iIndepFun.indepFun_finset₀`) and `IsChiMatrix.iIndepFun_projCoord`
  (discharging `hRowIndep` verbatim for `IsChiMatrix` with no extra assumptions).
- **CLT-free Case 3 for dense ternary (`χ`) JL + Orthus Thm 6 refutation**
  ([`Talon/Case3Fourier.lean`](../Case3Fourier.lean)) — closes the dense ternary Case 3 per-row
  (`chi_row_fejer_bound`), `n`-row (`chi_case3_fejer_bound`, with `hRowIndep` discharged internally),
  and **verbatim `Talon.Case3Hyp` (`case3_of_fejer`)** directly on `ℤ/qℤ` via `ChiCharFun` +
  `FejerSmallBall` + `BlockIndep`, with **0 `BerryEsseenHyp`, 0 `GaussianSmallBallHyp`, and no
  wrap-around split or sub-vector `v`-construction** (for any `P.α ≤ P.b / 240`, `(1/2)^P.n ≤ κ`).
  Also machine-checks the **Orthus Theorem 6 Gaussian-heuristic refutation** on 2-sparse witnesses
  (`IsChiEntry.prob_one_eq_quarter`, `orthus_two_sparse_perRow : Pr[|χ₁+χ₂| ≤ 1] = 7/8`, and
  `orthus_two_sparse_violation : 2⁻⁵⁰ < (7/8)^256`).
- **Kane–Nelson block-sparse JL — complete 0-axiom 128-bit mod-`q` soundness**
  ([`Talon/KaneNelson.lean`](../KaneNelson.lean),
  [`Talon/KaneNelsonMoments.lean`](../KaneNelsonMoments.lean),
  [`Talon/KaneNelsonCase1.lean`](../KaneNelsonCase1.lean)) — end-to-end formalization with **0
  analytic axioms**:
  * **Case 2 (peaked witness):** deterministic pigeonhole (`knBlock_at_most_one_row`),
    per-block `≤ 1/B` (`knBlock_case2_perBlock`), `IsKNBlock.indep_hash_rest` (via π–λ), and
    `s`-block product `≤ pˢ` (`knMatrix_iInter_blocks_le`).
  * **Case 3 (spread long witness):** block row-sum cancellation (`knBlock_rowSum_eq`),
    Cauchy–Schwarz modular lift (`abs_centeredMod_sum_le_sqrt_mul_l2Norm`), CLT-free Fejér
    per-block bound (`knBlock_case3_perBlock`), and analytical head+telescoping tail bound
    (`fejer_kn_numerator_le_16`).
  * **Exact 1st–4th central block moments & simplex bounds** (`Talon/KaneNelsonMoments.lean`):
    `knBlockEnergy_integral` (`E[Y] = S₂`), `knDelta_integral` (`E[Δ] = 0`),
    `knDelta_sq_integral` (`E[Δ²] = (2/B)(S₂² - S₄)`), `knDelta_cube_integral_nonneg` /
    `knDelta_cube_integral_le` (`0 ≤ E[Δ³] ≤ (8/B²) S₂(S₂² - S₄)`),
    `knDelta_fourth_integral_le` (`E[Δ⁴] ≤ (8/B)(S₄² - S₈) + (12/B² + 48/B³)(S₂² - S₄)²`), and
    `simplex_S4_sq_sub_S8_le_half_mul` (`S₄² - S₈ ≤ S₄(1 - S₄)/2 ≤ 1/8`).
  * **Case 1 & full 3-case 128-bit assembly** (`Talon/KaneNelsonCase1.lean`): Hoeffding no-wrap
    union bound (`IsKNBlock.hasSubgaussianMGF_coord`, `IsKNMatrix.prob_exists_coord_ge_le`),
    Rolle quartic 4-moment Chernoff lower tail at `B = 32, s = 32, λ = 5`
    (`exp_neg_five_integral_le_32`, `case1_lower_tail_32x32`), and the complete 0-axiom theorem
    `knMatrix_modq_soundness_1024`: for `n = 1024 = 32 × 32`, `0 < θ ≤ q / 56000`, `θ ≤ ‖w‖₂`,
    `Pr[‖Jw mod q‖₂ ≤ √5 · θ] ≤ 2⁻¹²⁸`.
  * **Universal 128-bit ℓ₂ completeness upper tail & two-sided theorem**
    ([`Talon/KaneNelsonUpperTail.lean`](../KaneNelsonUpperTail.lean)): exact Hubbard–Stratonovich
    identity (`IsKNBlock.lintegral_exp_energy_eq_gauss`) + pointwise weighted AM–GM dimension
    elimination (`knBlock_mgf_le_sup_equal_weight`) + 2-piece closed-form Gaussian shift bound
    (`light_regime_bound_32`, `0 < t ≤ 1/9`) + rescaled AM–GM and 4-line martingale induction
    (`knFinMGF_succ_le`, `heavy_regime_bound_32`, `1/9 < t ≤ 1`) yield the universal single-block
    MGF bound `E[exp(2 Y_b(u))] ≤ (29/25)^32` (`IsKNBlock.exp_two_energy_integrable_and_le_32`)
    for every unit vector `u` and every dimension `m`. Over `s = 32` independent blocks:
    `knMatrix_upper_tail_1024_129` (`Pr[11·‖w‖₂ ≤ ‖Jw‖₂] ≤ 2⁻¹²⁹`),
    `knMatrix_upper_tail_1024` (`Pr[11·‖w‖₂ < ‖Jw‖₂] ≤ 2⁻¹²⁸` for all `w`),
    `knMatrix_two_sided_1024` (`Pr[‖Jw‖₂ ≤ √5·‖w‖₂ ∨ 11·‖w‖₂ ≤ ‖Jw‖₂] ≤ 2⁻¹²⁸`), and the bundled
    completeness + mod-`q` soundness theorem `knMatrix_complete_and_sound_1024`.

## Assumed analytic inputs (named hypotheses — NOT proved here)

These are the localized gaps. Anything depending on them carries the hypothesis explicitly.

- **`Talon.Analytic.BerryEsseenHyp`** ([`Talon/Analytic/BerryEsseen.lean`](../Analytic/BerryEsseen.lean)) —
  the Lyapunov-form quantitative CLT. Absent from Mathlib (only a *qualitative* CLT exists). This is
  **THE irreducible gap** for the RoKoko/BS23 route (N2 Case 3, Conjecture 1). Stability: **assumed**.
- **`Talon.Analytic.GaussianSmallBallHyp`** ([`Talon/Analytic/GaussianSmallBall.lean`](../Analytic/GaussianSmallBall.lean)) —
  the Gaussian **central small-ball**: a centered Gaussian in the Case-3 variance window puts mass
  `≤ p₀` on any single half-width-`c` interval (`c` a small fraction of `q`), uniformly in location.
  This is RoKoko's `0.39`, the **second irreducible analytic input** of Case 3 (alongside Berry–Esseen).
  Absent from Mathlib (no Gaussian interval-mass/density-peak bound) and **not** derivable from
  Berry–Esseen. The mod-`q` wrap-around is *not* part of it — that is handled by the sub-Gaussian tail
  of the row inner product (**N0**, already proved), so only one Berry–Esseen application is needed
  and the per-row bad probability is `p = p₀ + 2·esseenConst·L/√v + (tiny) < 1`. Stability: **assumed**.
- **`Talon.Analytic.ChiSquaredTailHyp`** ([`Talon/Analytic/ChiSquared.lean`](../Analytic/ChiSquared.lean)) —
  χ²_n tail bounds. **Derivable** from Mathlib's `Gamma` distribution + MGF/Chernoff (χ² = Gamma(n/2,2));
  assumed for now, expected to be discharged in-tree. Stability: **assumed (derivable)**.
- **`Talon.Analytic.SqNormConcentrationHyp`** ([`Talon/Analytic/SubExponential.lean`](../Analytic/SubExponential.lean)) —
  the **GHL21 concentration bound** for `‖Jw‖₂²/‖w‖₂²` (squared-ratio form), i.e. sub-exponential
  Bernstein applied to `∑ⱼ⟨rⱼ,w⟩²`. **Derivable** but Mathlib lacks the sub-exponential layer.
  Stability: **assumed (derivable)**. *Discharge targets (come back to these):* (a) the χ²/Gaussian
  route via `ChiSquaredTailHyp` (= GHL21's own argument, made rigorous; Mathlib-`Gamma`-derivable);
  (b) the discrete sub-exponential Bernstein layer (Achlioptas-rigorous; build from scratch).

## Target statements (to be proved; currently `…_Statement : Prop` defs)

Do not depend on these as if proved — they are formal targets, not theorems, until a `theorem`
discharging them appears and this file is updated.

- **N2 cases** ([`Talon/RoKoko.lean`](../RoKoko.lean)) — `Case3Hyp` is now **Proved** unconditionally
  via the Fejér route (`Talon.case3_of_fejer` in [`Talon/Case3Fourier.lean`](../Case3Fourier.lean), 0
  axioms, no Berry–Esseen). `Case1Hyp` (→ *truncated* norm preservation) and `Case2Hyp` (Chernoff)
  are the two remaining dense-`χ` per-case targets; meanwhile the block-sparse Kane–Nelson analog
  is completely proved end-to-end across all three cases (`Talon.KaneNelson.knMatrix_modq_soundness_1024`).
- **Discharge `JLScalingHyp`** — the remaining substance behind Conjecture 1: build quantitative
  (rate-carrying) versions of N1 (Pillar 1, via Bernstein) and N2 (Pillar 2, via `BerryEsseenHyp` +
  uniform `p(α,β)<1`) to *construct* a working schedule. This is the genuinely conjectural core.
- **L7, L9, L9a, L10** ([`Talon/LNP.lean`](../LNP.lean)) — the LNP22 Berry–Esseen-free route. L7 (ℓ∞ ARP)
  and L9a (symmetrization) are fully rigorous; L10/L9 bottom out at `ChiSquaredTailHyp`, not
  Berry–Esseen.

## Research / conjectured

- **Conjecture 1** ([`Talon/Research/Conjecture.lean`](../Research/Conjecture.lean)) — asymptotic
  `Θ(√log(1/κ))` scaling, tagged `JLRegime.conjectured`. Stability: **research / conjectured**.
  Built in CI, not in `import Talon`.
  - **`Conjecture1_Statement` is now non-vacuous**: it asserts a parameter *schedule* that *achieves*
    the JL guarantee (`AchievesJL` = Lemma 5 (I)+(II) bodies) at each `κ`, AND has the `Θ`
    asymptotics. (The original skeleton form — "functions with these growth rates exist" — was
    trivially true; the content is coupling the rates to the guarantee.)
  - **`conjecture1_of_jlScaling` (PROVEN reduction)**: `JLScalingHyp q → Conjecture1_Statement q`.
    Proved content = the Landau packaging (pointwise `∀κ∈(0,1)` rate bounds ↦ `Θ` as `κ→0⁺`, via
    `eventually_of_mem` on `Ioo 0 1 ∈ 𝓝[>] 0`). `JLScalingHyp` (a schedule achieving the guarantee
    with explicit rates) is the sharp residual; discharging it reduces to N1 + Bernstein (Pillar 1)
    and N2 with `BerryEsseenHyp` + the uniform `p(α,β)<1` claim (Pillar 2 / Case 3 — the open nub).

- **Grinding harness** ([`Talon/Research/Harness.lean`](../Research/Harness.lean)) — the structure for
  attacking the conjecture with the deep machinery abstracted away.
  - **Explicit tool interfaces**: `ConcentrationInterface c` (`≤ 2e^{−cε²n}`, Pillar 1, ← Bernstein/χ²)
    and `AntiConcentrationInterface p c₀ c₁ q` (`≤ pⁿ` with `p<1`, Pillar 2, ← Berry–Esseen).
    **The anti-concentration interface is regime-restricted** (`α ≤ c₀·b` sub-modulus, `α ≤ c₁·√n`
    sub-typical): the earlier unrestricted-`α` version was *false* (for large `α` the bad event is the
    whole space, so no `p<1` could satisfy it) — a non-dischargeable hypothesis. The regime is exactly
    where Berry–Esseen gives uniform `p<1`, and the schedule must keep the threshold inside it
    (`hreg0`/`hreg1`) — the `α/b` coordination RoKoko hedges on.
  - **`FeasibleSchedule c p q`** — a schedule `κ↦(n,α,β,b)` plus the *concrete inequalities*
    (`hP1`,`hP2` make both interface failures `≤ κ`; `hnΘ`,`hαΘ`,`hβΘ`,`hbΘ` give the `Θ` rates).
    **Constructing one is the grind** — a finite list of `exp`/`log`/`pow`/`Θ` inequalities, no
    probability.
  - **`conjecture1_of_interfaces` (PROVEN)**: `ConcentrationInterface c → AntiConcentrationInterface
    p q → FeasibleSchedule c p q → Conjecture1_Statement q`. Pure assembly. So the conjecture is now
    `(two standard tools, deferred) + (one concrete inequality bundle, grindable)`.

- **First grinding pass** ([`Talon/Research/GrindPass.lean`](../Research/GrindPass.lean)) — an explicit
  candidate schedule `n κ = ⌈M·log(2/κ)⌉` (`M = max(4/c, 1/log(1/p))`), `α=√(n/4)`, `β=√(3n/4)`,
  `b=√n`, with the **two failure bounds proved**:
  - `grind_hP2` (PROVEN): `pⁿ ≤ κ` — `n ≥ (1/log(1/p))·log(2/κ)` ⟹ `n·log(1/p) ≥ log(1/κ)` ⟹
    `pⁿ = e^{−n log(1/p)} ≤ e^{log κ} = κ`.
  - `grind_hP1` (PROVEN): `2e^{−c(1/2)²n} ≤ κ` — `n ≥ (4/c)·log(2/κ)` ⟹ `e^{−(c/4)n} ≤ e^{log(κ/2)}
    = κ/2`.
  - `grind_hnΘ` (PROVEN): `n κ = ⌈M·log(2/κ)⌉ = Θ(log(1/κ))` — lower `M·log(1/κ) ≤ n κ`
    (`Nat.le_ceil` + `log(2/κ) ≥ log(1/κ)`); upper `n κ ≤ (M+1)·log(1/κ)` eventually
    (`Nat.ceil_lt_add_one` + `log(1/κ) > M·log2+1` once `κ < e^{−(M·log2+1)}`).
  - `grind_hnΘ` (PROVEN) + `windowLo_half_le` (PROVEN, discharges both regime conditions `hreg0`/`hreg1`
    for regime widths `≥ 1/2`, since `α = √(n/4) = √n/2` sits at `α/b = 1/2`).
  - `grindSchedule` now assembles `hP1`/`hP2`/`hnΘ`/`hreg0`/`hreg1` + plumbing into a
    `FeasibleSchedule`, leaving only the **three `√`-image rate obligations `hαΘ`/`hβΘ`/`hbΘ` as
    explicit premises** — the next grind chunk (each is `√·` of `hnΘ`). Then
    `conjecture1_of_interfaces (…) (grindSchedule …)` closes the conjecture modulo the two
    (now faithful) tool interfaces + those three rate bounds.

## Out of scope (for now)

- A `JLSource` typeclass unifying χ / Bin₂ / Gaussian. Deliberately deferred — current code uses
  concrete per-distribution predicates (`IsChiEntry`, `IsBin2Matrix`) for speed; a typeclass refactor
  is a clean follow-up once the proofs settle.
- Building Berry–Esseen itself in Lean (smoothing inequality + characteristic functions): a large
  independent project.
