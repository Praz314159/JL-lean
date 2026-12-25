# Changelog

All notable changes to `talon-lean`. Format follows Keep a Changelog.

## [0.1.0] — 2026-12-25

### Added
- **Zero-axiom CLT-free modular random-projection library (`Talon/`):**
  - Core measure-theoretic probability models (`IsChiEntry`, `IsChiMatrix`, `IsBin2Matrix`) and centered-residue geometry (`Talon/Defs.lean`).
  - Dense $\ell_\infty$ two-sparse comb counterexample and $256$-row impossibility for $\gamma \ge 1/2$ (`Talon/DenseImpossibility.lean`).
  - Fejér small-ball kernel (`Talon/Analytic/FejerSmallBall.lean`) and characteristic-function stack (`Talon/Analytic/ChiCharFun.lean`) bypassing Berry–Esseen / CLT heuristics.
  - Sharp zero-axiom Cramér–Chernoff mod-$`q`$ soundness and bounded $128$-nonce resampling union bounds for $256$-row dense $`\mathrm{Bin}_1`$ (`Talon/Bin1CramerChernoff.lean`) and $2$-level composed $`\mathrm{Bin}_1^{(2)}`$ (`Talon/ComposedBin1Modular.lean`).
  - Exact $128$-bit completeness, two-sided $`\ell_2`$ concentration, and mod-$`q`$ soundness for flat $`\mathrm{KN}(32, 32, M)`$ (`Talon/KaneNelson*.lean`), sublinear top-down Kronecker transpose contraction (`Talon/StructuredKaneNelson.lean`), and $`\ell`$-level composed $`\mathrm{KN}^{(\ell)}`$ chains (`Talon/ComposedKNModular.lean`).
  - Asymptotic $\Theta(\log(1/\varepsilon))$ CLT-free scaling for dense $\mathrm{Bin}_1$ (`Talon/AsymptoticJL.lean`) and block-sparse $\mathrm{KN}(s, 32, M)$ (`Talon/AsymptoticKN.lean`), unconditionally discharging **RoKoko Conjecture 1** for every $q \ge 2$ (`Talon/Research/Conjecture.lean`).
  - Multi-stage Double AM–GM linear Module-SIS proof-size floor and fixed-point contraction barrier (`Talon/SisFloor.lean`).
- **Verification & CI discipline:**
  - Lean `v4.31.0` + Mathlib `v4.31.0`; `lake build` green across `Talon`, `Talon.Research`, `Talon.Examples`, and `Talon.Tests`.
  - Zero `sorry`s and zero custom axioms (`[propext, Classical.choice, Quot.sound]` only), enforced in CI (`.github/workflows/ci.yml`).

### Changed
- Renamed root Lean package, source tree, and namespace from `JL` to `Talon` (`import Talon`), and removed the obsolete empty `References/` placeholder directory.
