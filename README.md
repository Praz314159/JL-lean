<p align="center">
  <img src="assets/talon-lean-plate.png" alt="Talon-Lean — Exact Modular Projection Bounds" width="840">
</p>

Zero-axiom Lean 4 + Mathlib formal verification for **Talon** and [*Birds of a Feather Fold Together*](https://eprint.iacr.org/2026/3585) (IACR ePrint 2026/3585 — Kestrel, Peregrine, and $`\mathrm{Kestrel}_{\mathbb{F}_2}`$).

This repository mechanizes the central-limit-free modular random-projection foundation (`Talon`, ~17.4k lines in core `Talon/`, ~18.0k lines total) and the linear Module-SIS folding floor (`Talon.SisFloor`): dense $`\ell_\infty`$ impossibilities, sharp zero-axiom Cramér-Chernoff bounds for 256-row dense $`\mathrm{Bin}_1`$ ($`S_{\mathrm{proj}} \lt 2.25\times`$) and 2-level composed $`\mathrm{Bin}_1^{(2)}`$ ($`S_{\mathrm{proj}} \lt 6\times`$)—including bounded 128-nonce resampling union bounds—exact 128-bit flat and Kronecker-composed Kane-Nelson bounds over arbitrary integer moduli $`q \ge 2`$, an unconditional proof of **RoKoko Conjecture 1** (asymptotic modular JL and KN scaling) without Berry-Esseen or Gaussian heuristics, and the Double AM-GM Module-SIS proof-size floor.

---

## Verification Status

- **Toolchain:** Lean `v4.31.0` + Mathlib `v4.31.0` (`lake build`).
- **Zero `sorry`, zero custom axioms:** Every headline theorem depends solely on Lean's standard core axioms `[propext, Classical.choice, Quot.sound]`, enforced in CI across all of `Talon/` ([`.github/workflows/ci.yml`](.github/workflows/ci.yml)).
- **Companion implementation:** [`Talon`](https://github.com/Praz314159/Talon).
- **Engineering & AI policy:** [`AGENTS.md`](AGENTS.md) (`CLAUDE.md`).

---

## Verified Headline Theorems

| Paper Result | Lean Theorem | Module |
| :--- | :--- | :--- |
| Dense $\ell_\infty$ two-sparse counterexample (Prop. 3.1) | `Talon.dense_two_sparse_counterexample` | `Talon/DenseImpossibility.lean` |
| Dense $256$-row $\ell_\infty$ impossibility for $\gamma \ge 1/2$ (Thm. 3.2) | `Talon.dense_linf_256_impossible` | `Talon/DenseImpossibility.lean` |
| Asymptotic CLT-free modular $\mathrm{Bin}_1$ JL scaling (Thm. 3.5) | `Talon.Asymptotic.asymptotic_dense_jl` | `Talon/AsymptoticJL.lean` |
| **RoKoko Conjecture 1** (unconditional, every $q \ge 2$) | `Talon.Research.conjecture1_proved` | `Talon/Research/Conjecture.lean` |
| Exact 128-bit completeness & mod-$`q`$ soundness for $`\mathrm{KN}(32, 32, M)`$ (Thm. 3.8) | `Talon.KaneNelson.knMatrix_complete_and_sound_1024` | `Talon/KaneNelsonUpperTail.lean` |
| Two-sided $`\ell_2`$ concentration for $`\mathrm{KN}(32, 32, M)`$ | `Talon.KaneNelson.knMatrix_two_sided_1024` | `Talon/KaneNelsonUpperTail.lean` |
| $`\ell`$-level composed $`\mathrm{KN}^{(\ell)}`$ completeness & mod-$`q`$ soundness (Thm. 3.14) | `Talon.ComposedKNModular.KNChain.completeness`, `modq_soundness`, `two_level_128` | `Talon/ComposedKNModular.lean` |
| Top-down Kronecker transpose contraction | `Talon.StructuredKaneNelson.knStage_verifier_contraction` | `Talon/StructuredKaneNelson.lean` |
| Sharp 256-row $`\mathrm{Bin}_1`$ mod-$`q`$ soundness & 128-nonce union bound (Table 4) | `Talon.Bin1CramerChernoff.bin1_256_modq_soundness`, `bin1_256_modq_soundness_128nonce`, `bin1_extraction_factor_lt_225` | `Talon/Bin1CramerChernoff.lean` |
| 2-level composed $`\mathrm{Bin}_1^{(2)}`$ mod-$`q`$ soundness & 128-nonce union bound (Table 4) | `Talon.ComposedBin1Modular.bin1_2level_modq_soundness`, `bin1_2level_modq_soundness_128nonce`, `bin1_2level_extraction_factor_lt_6` | `Talon/ComposedBin1Modular.lean` |
| Linear-folding Double AM-GM Module-SIS proof-size floor (Prop. 4.7) | `Talon.SisFloor.double_am_gm_total_floor`, `fixed_point_barrier`, `concrete_r64_q32_leaf_floor_gt_18800` | `Talon/SisFloor.lean` |
| Asymptotic CLT-free modular $\mathrm{KN}(s, 32, M)$ scaling (Thm. A.7) | `Talon.AsymptoticKN.asymptotic_kn_32` | `Talon/AsymptoticKN.lean` |

---

## Library Import & Module Layout

```lean
import Talon   -- full modular projection library (dense JL, flat & composed KN, SisFloor, asymptotic scaling)
```

`Talon.Research`, `Talon.Examples`, and `Talon.Tests` are separate libraries built in CI and excluded from `import Talon`.

| Path | Contents |
| :--- | :--- |
| `Talon/Defs.lean` | Probability models (`IsChiEntry`, `IsChiMatrix`, `IsBin2Matrix`) and centered-residue geometry (`l2Norm`, `sqNorm`, `centeredMod`, `normInf`, `projModL2Norm`) |
| `Talon/Analytic/` | Fejér small-ball kernel (`FejerSmallBall.lean`), characteristic functions (`ChiCharFun.lean`), and sub-Gaussian / moment helpers |
| `Talon/DenseImpossibility.lean` | Two-sparse comb counterexample and $256$-row dense $\ell_\infty$ impossibility for $\gamma \ge 1/2$ |
| `Talon/KaneNelson.lean` | Block-sparse $`\mathrm{KN}(s, B, M)`$ model, exact even-$`q`$ endpoint identity, and peaked-witness pigeonhole |
| `Talon/KaneNelsonMoments.lean` | Exact order-4 block central moments and quartic Hermite majorant for $`e^{-5y}`$ |
| `Talon/KaneNelsonCase1.lean` | No-wrap Hoeffding bound, quartic lower tail, row-sum Fejér bound, and 128-bit mod-$`q`$ soundness |
| `Talon/KaneNelsonUpperTail.lean` | Hubbard-Stratonovich dimension elimination, universal $`\ell_2`$ upper tail, and full $`\mathrm{KN}(32, 32, M)`$ theorem |
| `Talon/StructuredKaneNelson.lean` | Kronecker-structured stages and sublinear top-down verifier transpose contraction |
| `Talon/ComposedKNModular.lean` | $`\ell`$-level composed $`\mathrm{KN}^{(\ell)}`$ chains: completeness, mod-$`q`$ soundness, and $`\ell = 2`$ 128-bit corollary |
| `Talon/AsymptoticJL.lean` | Universal $`\Theta(\log(1/\varepsilon))`$ rows with $`\alpha, \beta, b = \Theta(\sqrt{\log(1/\varepsilon)})`$ for dense $`\mathrm{Bin}_1`$ |
| `Talon/AsymptoticKN.lean` | Matching asymptotic $`\Theta(\sqrt{\log(1/\varepsilon)})`$ scaling for block-sparse $`\mathrm{KN}(s, 32, M)`$ |
| `Talon/Bin1CramerChernoff.lean` | Zero-axiom 3-case Hubbard-Stratonovich Cramér-Chernoff lower tail, mod-$`q`$ soundness, and 128-nonce union bound for 256-row $`\mathrm{Bin}_1`$ |
| `Talon/ComposedBin1Modular.lean` | Stage-1 Jensen lower tail, 2-level composed $`\mathrm{Bin}_1^{(2)}`$ 128-bit mod-$`q`$ soundness, and 128-nonce union bound |
| `Talon/SisFloor.lean` | Multi-stage Module-SIS commitment-vs-witness Double AM-GM lower bound and fixed-point contraction barrier |
| `Talon/Research/Conjecture.lean` | Unconditional discharge of `Conjecture1_Statement` (RoKoko Conjecture 1) |
| `Talon/RoKoko.lean`, `Talon/LNP.lean`, `Talon/Case3Fourier.lean` | Dense JL / LNP22 / Fejér Case-3 interfaces |
| `Talon/Examples/Concrete.lean`, `Talon/Tests/Smoke.lean` | Concrete parameter checks and computable smoke tests |

---

## Build

```bash
lake exe cache get   # fetch prebuilt Mathlib (first time only)
lake build
```

---

## Citation

If you use `talon-lean` in your work, please cite [*Birds of a Feather Fold Together*](https://eprint.iacr.org/2026/3585):

```bibtex
@misc{cryptoeprint:2026/3585,
      author = {Prashanth Ramakrishna},
      title = {Birds of a Feather Fold Together},
      howpublished = {Cryptology {ePrint} Archive, Paper 2026/3585},
      year = {2026},
      url = {https://eprint.iacr.org/2026/3585}
}
```

---

## License

Apache License 2.0. See [`LICENSE`](LICENSE).
