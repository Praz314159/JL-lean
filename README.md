<p align="center">
  <img src="assets/talon-lean-plate.png" alt="Talon-Lean — Exact Modular Projection Bounds" width="840">
</p>

Zero-axiom Lean 4 + Mathlib formal verification for **Talon** and the paper *Birds of a Feather Fold Together* (Kestrel, Peregrine, and $`\mathrm{Kestrel}_{\mathbb{F}_2}`$).

This repository mechanizes the central-limit-free modular random-projection foundation (`JL`, ~17.4k lines in core `JL/`, ~18.0k lines total) and the linear Module-SIS folding floor (`JL.SisFloor`): dense $`\ell_\infty`$ impossibilities, sharp zero-axiom Cramér-Chernoff bounds for 256-row dense $`\mathrm{Bin}_1`$ ($`S_{\mathrm{proj}} \lt 2.25\times`$) and 2-level composed $`\mathrm{Bin}_1^{(2)}`$ ($`S_{\mathrm{proj}} \lt 6\times`$)—including bounded 128-nonce resampling union bounds—exact 128-bit flat and Kronecker-composed Kane-Nelson bounds over arbitrary integer moduli $`q \ge 2`$, an unconditional proof of **RoKoko Conjecture 1** (asymptotic modular JL and KN scaling) without Berry-Esseen or Gaussian heuristics, and the Double AM-GM Module-SIS proof-size floor.

---

## Verification Status

- **Toolchain:** Lean `v4.31.0` + Mathlib `v4.31.0` (`lake build`).
- **Zero `sorry`, zero custom axioms:** Every headline theorem depends solely on Lean's standard core axioms `[propext, Classical.choice, Quot.sound]`, enforced in CI across all of `JL/` ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)).
- **Companion implementation:** [`Talon`](https://github.com/Praz314159/Talon).
- **Engineering & AI policy:** [`AGENTS.md`](AGENTS.md) (`CLAUDE.md`).

---

## Verified Headline Theorems

| Paper Result | Lean Theorem | Module |
| :--- | :--- | :--- |
| Dense $\ell_\infty$ two-sparse counterexample (Prop. 3.1) | `JL.dense_two_sparse_counterexample` | `JL/DenseImpossibility.lean` |
| Dense $256$-row $\ell_\infty$ impossibility for $\gamma \ge 1/2$ (Thm. 3.2) | `JL.dense_linf_256_impossible` | `JL/DenseImpossibility.lean` |
| Asymptotic CLT-free modular $\mathrm{Bin}_1$ JL scaling (Thm. 3.5) | `JL.Asymptotic.asymptotic_dense_jl` | `JL/AsymptoticJL.lean` |
| **RoKoko Conjecture 1** (unconditional, every $q \ge 2$) | `JL.Research.conjecture1_proved` | `JL/Research/Conjecture.lean` |
| Exact 128-bit completeness & mod-$`q`$ soundness for $`\mathrm{KN}(32, 32, M)`$ (Thm. 3.8) | `JL.KaneNelson.knMatrix_complete_and_sound_1024` | `JL/KaneNelsonUpperTail.lean` |
| Two-sided $`\ell_2`$ concentration for $`\mathrm{KN}(32, 32, M)`$ | `JL.KaneNelson.knMatrix_two_sided_1024` | `JL/KaneNelsonUpperTail.lean` |
| $`\ell`$-level composed $`\mathrm{KN}^{(\ell)}`$ completeness & mod-$`q`$ soundness (Thm. 3.14) | `JL.ComposedKNModular.KNChain.completeness`, `modq_soundness`, `two_level_128` | `JL/ComposedKNModular.lean` |
| Top-down Kronecker transpose contraction | `JL.StructuredKaneNelson.knStage_verifier_contraction` | `JL/StructuredKaneNelson.lean` |
| Sharp 256-row $`\mathrm{Bin}_1`$ mod-$`q`$ soundness & 128-nonce union bound (Table 4) | `JL.Bin1CramerChernoff.bin1_256_modq_soundness`, `bin1_256_modq_soundness_128nonce`, `bin1_extraction_factor_lt_225` | `JL/Bin1CramerChernoff.lean` |
| 2-level composed $`\mathrm{Bin}_1^{(2)}`$ mod-$`q`$ soundness & 128-nonce union bound (Table 4) | `JL.ComposedBin1Modular.bin1_2level_modq_soundness`, `bin1_2level_modq_soundness_128nonce`, `bin1_2level_extraction_factor_lt_6` | `JL/ComposedBin1Modular.lean` |
| Linear-folding Double AM-GM Module-SIS proof-size floor (Prop. 4.7) | `JL.SisFloor.double_am_gm_total_floor`, `fixed_point_barrier`, `concrete_r64_q32_leaf_floor_gt_18800` | `JL/SisFloor.lean` |
| Asymptotic CLT-free modular $\mathrm{KN}(s, 32, M)$ scaling (Thm. A.7) | `JL.AsymptoticKN.asymptotic_kn_32` | `JL/AsymptoticKN.lean` |

---

## Library Import & Module Layout

```lean
import JL   -- full modular projection library (dense JL, flat & composed KN, SisFloor, asymptotic scaling)
```

`JL.Research`, `JL.Examples`, and `JL.Tests` are separate libraries built in CI and excluded from `import JL`.

| Path | Contents |
| :--- | :--- |
| `JL/Defs.lean` | Probability models (`IsChiEntry`, `IsChiMatrix`, `IsBin2Matrix`) and centered-residue geometry (`l2Norm`, `sqNorm`, `centeredMod`, `normInf`, `projModL2Norm`) |
| `JL/Analytic/` | Fejér small-ball kernel (`FejerSmallBall.lean`), characteristic functions (`ChiCharFun.lean`), and sub-Gaussian / moment helpers |
| `JL/DenseImpossibility.lean` | Two-sparse comb counterexample and $256$-row dense $\ell_\infty$ impossibility for $\gamma \ge 1/2$ |
| `JL/KaneNelson.lean` | Block-sparse $`\mathrm{KN}(s, B, M)`$ model, exact even-$`q`$ endpoint identity, and peaked-witness pigeonhole |
| `JL/KaneNelsonMoments.lean` | Exact order-4 block central moments and quartic Hermite majorant for $`e^{-5y}`$ |
| `JL/KaneNelsonCase1.lean` | No-wrap Hoeffding bound, quartic lower tail, row-sum Fejér bound, and 128-bit mod-$`q`$ soundness |
| `JL/KaneNelsonUpperTail.lean` | Hubbard-Stratonovich dimension elimination, universal $`\ell_2`$ upper tail, and full $`\mathrm{KN}(32, 32, M)`$ theorem |
| `JL/StructuredKaneNelson.lean` | Kronecker-structured stages and sublinear top-down verifier transpose contraction |
| `JL/ComposedKNModular.lean` | $`\ell`$-level composed $`\mathrm{KN}^{(\ell)}`$ chains: completeness, mod-$`q`$ soundness, and $`\ell = 2`$ 128-bit corollary |
| `JL/AsymptoticJL.lean` | Universal $`\Theta(\log(1/\varepsilon))`$ rows with $`\alpha, \beta, b = \Theta(\sqrt{\log(1/\varepsilon)})`$ for dense $`\mathrm{Bin}_1`$ |
| `JL/AsymptoticKN.lean` | Matching asymptotic $`\Theta(\sqrt{\log(1/\varepsilon)})`$ scaling for block-sparse $`\mathrm{KN}(s, 32, M)`$ |
| `JL/Bin1CramerChernoff.lean` | Zero-axiom 3-case Hubbard-Stratonovich Cramér-Chernoff lower tail, mod-$`q`$ soundness, and 128-nonce union bound for 256-row $`\mathrm{Bin}_1`$ |
| `JL/ComposedBin1Modular.lean` | Stage-1 Jensen lower tail, 2-level composed $`\mathrm{Bin}_1^{(2)}`$ 128-bit mod-$`q`$ soundness, and 128-nonce union bound |
| `JL/SisFloor.lean` | Multi-stage Module-SIS commitment-vs-witness Double AM-GM lower bound and fixed-point contraction barrier |
| `JL/Research/Conjecture.lean` | Unconditional discharge of `Conjecture1_Statement` (RoKoko Conjecture 1) |
| `JL/RoKoko.lean`, `JL/LNP.lean`, `JL/Case3Fourier.lean` | Dense JL / LNP22 / Fejér Case-3 interfaces |
| `JL/Examples/Concrete.lean`, `JL/Tests/Smoke.lean` | Concrete parameter checks and computable smoke tests |

---

## Build

```bash
lake exe cache get   # fetch prebuilt Mathlib (first time only)
lake build
```

---

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
