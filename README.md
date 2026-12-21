# talon-lean — Lean 4 formal verification for Talon / Kestrel

A zero-axiom Lean 4 + Mathlib formal verification repository for the **Talon** lattice proof-system stack and the paper *Birds of a Feather Fold Together* (Kestrel, Peregrine, and KestrelBin).

The current release completely formalizes the CLT-free modular random-projection foundation (`JL`) and the Double AM--GM Module-SIS folding floor (`JL.SisFloor`): dense $\ell_\infty$ impossibilities, sharp zero-axiom Cramér--Chernoff bounds for 256-row dense $\mathrm{Bin}_1$ ($S_{\mathrm{proj}} = 2.25\times$) and 2-level composed $\mathrm{Bin}_1^{(2)}$ ($S_{\mathrm{proj}} < 6\times$), exact 128-bit flat and Kronecker-composed Kane--Nelson bounds over arbitrary integer moduli $q \ge 2$, an unconditional proof of **RoKoko Conjecture 1** (asymptotic modular JL & KN scaling) without Berry--Esseen or Gaussian heuristics, and the multi-stage Module-SIS commitment-vs-witness AM--GM floor. Future milestones extend this core to the Kestrel denominator-reset extractor, Peregrine, and KestrelBin.

## Status
- **Builds green** on Lean `v4.31.0` + Mathlib `v4.31.0` (`lake build`).
- **0 `sorry`, 0 custom axioms** — every headline theorem depends solely on Lean's core `[propext, Classical.choice, Quot.sound]`, CI-enforced over all of `JL/` ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)).
- Contributor & AI policy: [`AGENTS.md`](AGENTS.md) (⇄ `CLAUDE.md`).

## Verified headline theorems

| Paper result | Lean theorem | Module |
|---|---|---|
| Dense $\ell_\infty$ two-sparse counterexample (Prop. 3.1) | `JL.dense_two_sparse_counterexample` | `JL/DenseImpossibility.lean` |
| Dense 256-row $\ell_\infty$ impossibility for $\gamma \ge 1/2$ (Thm. 3.2) | `JL.dense_linf_256_impossible` | `JL/DenseImpossibility.lean` |
| Exact 128-bit completeness & mod-$q$ soundness for $\KN(32, 32, M)$ (Thm. 3.7) | `JL.KaneNelson.knMatrix_complete_and_sound_1024` | `JL/KaneNelsonUpperTail.lean` |
| Two-sided $\ell_2$ concentration for $\KN(32, 32, M)$ | `JL.KaneNelson.knMatrix_two_sided_1024` | `JL/KaneNelsonUpperTail.lean` |
| $\ell$-level composed $\KN^{(\ell)}$ completeness & mod-$q$ soundness (Thm. 3.14) | `JL.ComposedKNModular.KNChain.completeness`, `modq_soundness`, `two_level_128` | `JL/ComposedKNModular.lean` |
| Top-down Kronecker transpose contraction | `JL.StructuredKaneNelson.knStage_verifier_contraction` | `JL/StructuredKaneNelson.lean` |
| Asymptotic CLT-free modular $\mathrm{Bin}_1$ JL scaling (Thm. A.7) | `JL.Asymptotic.asymptotic_dense_jl` | `JL/AsymptoticJL.lean` |
| **RoKoko Conjecture 1** (unconditional, every $q > 0$) | `JL.Research.conjecture1_proved` | `JL/Research/Conjecture.lean` |
| Asymptotic CLT-free modular $\KN(s, 32, M)$ scaling (Thm. A.8) | `JL.AsymptoticKN.asymptotic_kn_32` | `JL/AsymptoticKN.lean` |
| Sharp 256-row CLT-free $\mathrm{Bin}_1$ lower tail & mod-$q$ soundness ($S_{\mathrm{proj}} < 2.25\times$) | `JL.Bin1CramerChernoff.bin1_256_integer_lower_tail`, `bin1_256_modq_soundness`, `bin1_extraction_factor_lt_225` | `JL/Bin1CramerChernoff.lean` |
| 2-level composed $\mathrm{Bin}_1^{(2)}$ mod-$q$ soundness ($S_{\mathrm{proj}} < 6\times$, zero $\sqrt{M}$ loss) | `JL.ComposedBin1Modular.bin1_2level_modq_soundness`, `bin1_2level_extraction_factor_lt_6` | `JL/ComposedBin1Modular.lean` |
| Double AM--GM Module-SIS folding floor & fixed-point barrier | `JL.SisFloor.double_am_gm_total_floor`, `fixed_point_barrier`, `concrete_r64_q32_leaf_floor_gt_18800` | `JL/SisFloor.lean` |

## What you import
```lean
import JL   -- full modular projection library (dense JL, flat & composed KN, asymptotic scaling)
```
`JL.Research`, `JL.Examples`, and `JL.Tests` are separate libraries built in CI and excluded from `import JL`.

## Layout
| Path | Contents |
|---|---|
| `JL/Defs.lean` | Probability models (`IsChiEntry`, `IsChiMatrix`, `IsBin2Matrix`) and centered-residue geometry (`l2Norm`, `sqNorm`, `centeredMod`, `normInf`, `projModL2Norm`) |
| `JL/Analytic/` | Fejér small-ball kernel (`FejerSmallBall.lean`), characteristic functions (`ChiCharFun.lean`), and sub-Gaussian / moment helpers |
| `JL/DenseImpossibility.lean` | Two-sparse comb counterexample and 256-row dense $\ell_\infty$ impossibility for $\gamma \ge 1/2$ |
| `JL/KaneNelson.lean` | Block-sparse $\KN(s, B, M)$ model, exact even-$q$ endpoint identity, and peaked-witness pigeonhole |
| `JL/KaneNelsonMoments.lean` | Exact order-4 block central moments and quartic Hermite majorant for $e^{-5y}$ |
| `JL/KaneNelsonCase1.lean` | No-wrap Hoeffding bound, quartic lower tail, row-sum Fejér bound, and 128-bit mod-$q$ soundness |
| `JL/KaneNelsonUpperTail.lean` | Hubbard--Stratonovich dimension elimination, universal $\ell_2$ upper tail, and full `KN(32, 32, M)` theorem |
| `JL/StructuredKaneNelson.lean` | Kronecker-structured stages and sublinear top-down verifier transpose contraction |
| `JL/ComposedKNModular.lean` | $\ell$-level composed $\KN^{(\ell)}$ chains: completeness, mod-$q$ soundness, and $\ell = 2$ $128$-bit corollary |
| `JL/AsymptoticJL.lean` | Universal $\Theta(\log(1/\kappa))$ rows with $\alpha, \beta, b = \Theta(\sqrt{\log(1/\kappa)})$ for dense $\mathrm{Bin}_1$ |
| `JL/AsymptoticKN.lean` | Matching asymptotic $\Theta(\sqrt{\log(1/\kappa)})$ scaling for block-sparse $\KN(s, 32, M)$ |
| `JL/Bin1CramerChernoff.lean` | Zero-axiom 3-case Hubbard--Stratonovich Cramér--Chernoff lower tail and mod-$q$ soundness for 256-row dense $\mathrm{Bin}_1$ ($S_{\mathrm{proj}} < 2.25\times$) |
| `JL/ComposedBin1Modular.lean` | Stage-1 Jensen lower tail and full 2-level composed $\mathrm{Bin}_1^{(2)}$ 128-bit mod-$q$ soundness ($S_{\mathrm{proj}} < 6\times$) |
| `JL/SisFloor.lean` | Multi-stage Module-SIS commitment-vs-witness Double AM--GM lower bound and fixed-point contraction barrier |
| `JL/Research/Conjecture.lean` | Unconditional discharge of `Conjecture1_Statement` (RoKoko Conjecture 1) |
| `JL/RoKoko.lean`, `JL/LNP.lean`, `JL/Case3Fourier.lean` | Legacy dense JL / LNP22 / Fejér Case-3 interfaces |
| `JL/Examples/Concrete.lean`, `JL/Tests/Smoke.lean` | Concrete parameter checks and computable smoke tests |

## Build
```bash
lake exe cache get   # fetch prebuilt Mathlib (first time only)
lake build
```

## License
Apache License 2.0. See [`LICENSE`](LICENSE).
