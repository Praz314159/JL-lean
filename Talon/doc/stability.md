# `talon-lean` — Stability Tiers

What downstream consumers should expect from each part of the `Talon/` tree. All headline results in
*Birds of a Feather Fold Together* are mechanized with **0 `sorry`s and 0 custom axioms** (CI-enforced
over `Talon/` in [`.github/workflows/ci.yml`](../../.github/workflows/ci.yml)).

---

## Stable Public API (`import Talon`)

Every theorem in the modules below depends solely on Lean's standard core axioms
`[propext, Classical.choice, Quot.sound]`:

- **Probability model & centered-residue geometry** ([`Talon/Defs.lean`](../Defs.lean)):
  `IsChiEntry`, `IsChiMatrix`, `IsBin2Matrix`, `l2Norm`, `sqNorm`, `proj`, `normRatio`,
  `projModL2Norm`, `centeredMod`, `normInf`, `maskedProjModL2Norm`.
- **Analytic foundation** ([`Talon/Analytic/FejerSmallBall.lean`](../Analytic/FejerSmallBall.lean),
  [`Talon/Analytic/ChiCharFun.lean`](../Analytic/ChiCharFun.lean),
  [`Talon/Analytic/BlockIndep.lean`](../Analytic/BlockIndep.lean),
  [`Talon/Analytic/CombReduction.lean`](../Analytic/CombReduction.lean)):
  Fejér small-ball kernel, discrete characteristic-function bounds, and block independence helpers.
- **Dense $\ell_\infty$ impossibility** ([`Talon/DenseImpossibility.lean`](../DenseImpossibility.lean)):
  `Talon.dense_two_sparse_counterexample` (Prop. 3.1) and `Talon.dense_linf_256_impossible` (Thm. 3.2).
- **Sharp $256$-row $\mathrm{Bin}_1$ & composed $\mathrm{Bin}_1^{(2)}$ bounds**
  ([`Talon/Bin1CramerChernoff.lean`](../Bin1CramerChernoff.lean),
  [`Talon/ComposedBin1Modular.lean`](../ComposedBin1Modular.lean)):
  zero-axiom Cramér–Chernoff mod-$`q`$ soundness, $128$-nonce resampling union bounds, and extraction
  factors (`< 2.25` single-level, `< 6` two-level; Table 4).
- **Flat & Kronecker-composed Kane–Nelson bounds**
  ([`Talon/KaneNelson.lean`](../KaneNelson.lean),
  [`Talon/KaneNelsonMoments.lean`](../KaneNelsonMoments.lean),
  [`Talon/KaneNelsonCase1.lean`](../KaneNelsonCase1.lean),
  [`Talon/KaneNelsonUpperTail.lean`](../KaneNelsonUpperTail.lean),
  [`Talon/StructuredKaneNelson.lean`](../StructuredKaneNelson.lean),
  [`Talon/ComposedKNModular.lean`](../ComposedKNModular.lean)):
  exact $128$-bit completeness, two-sided $\ell_2$ concentration, mod-$`q`$ soundness (Thm. 3.8),
  top-down verifier transpose contraction, and $\ell$-level composed chains (Thm. 3.14).
- **Asymptotic CLT-free scaling** ([`Talon/AsymptoticJL.lean`](../AsymptoticJL.lean),
  [`Talon/AsymptoticKN.lean`](../AsymptoticKN.lean)):
  `Talon.Asymptotic.asymptotic_dense_jl` (Thm. 3.5) and `Talon.AsymptoticKN.asymptotic_kn_32` (Thm. A.7).
- **Linear Module-SIS folding floor** ([`Talon/SisFloor.lean`](../SisFloor.lean)):
  Double AM–GM total proof-size floor, fixed-point contraction barrier, and concrete $`R_{64}`$ / $`q_{32}`$
  leaf floor (Prop. 4.7).

---

## Separate CI-Built Libraries (Excluded from `import Talon`)

- **`Talon.Research`** ([`Talon/Research/Conjecture.lean`](../Research/Conjecture.lean)):
  unconditional discharge of RoKoko Conjecture 1 (`Talon.Research.conjecture1_proved`, every $`q \ge 2`$).
- **`Talon.Examples`** ([`Talon/Examples/Concrete.lean`](../Examples/Concrete.lean)):
  concrete parameter instantiations.
- **`Talon.Tests`** ([`Talon/Tests/Smoke.lean`](../Tests/Smoke.lean)):
  computable `#eval` / `native_decide` smoke checks (the only library where `native_decide` is permitted).

---

## Legacy Localized-Hypothesis Interfaces

The early scaffold modules ([`Talon/RoKoko.lean`](../RoKoko.lean), [`Talon/LNP.lean`](../LNP.lean),
[`Talon/Case3.lean`](../Case3.lean), [`Talon/Analytic/BerryEsseen.lean`](../Analytic/BerryEsseen.lean),
[`Talon/Analytic/ChiSquared.lean`](../Analytic/ChiSquared.lean),
[`Talon/Analytic/GaussianSmallBall.lean`](../Analytic/GaussianSmallBall.lean),
[`Talon/Analytic/SubExponential.lean`](../Analytic/SubExponential.lean)) are retained as compatibility
interfaces documenting the literature routes that assumed Gaussian/CLT hypotheses; none of the
headline theorems above depend on those `…Hyp` predicates.
