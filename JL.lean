/-
Copyright (c) 2026. Released under Apache 2.0 license.
JL-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.

Public umbrella. Imports the stable model + the two route statements + the analytic hypotheses and
the regime tag. Does NOT import `JL.Research`, `JL.Examples`, or `JL.Tests` (separate libraries,
built in CI but excluded here so downstream `import JL` stays lean).
-/
import JL.Defs
import JL.Regime
import JL.Analytic.BerryEsseen
import JL.Analytic.BlockIndep
import JL.Analytic.ChiCharFun
import JL.Analytic.CombReduction
import JL.Analytic.FejerSmallBall
import JL.Analytic.GaussianSmallBall
import JL.Analytic.ChiSquared
import JL.Analytic.SubExponential
import JL.RoKoko
import JL.Case3
import JL.Case3Fourier
import JL.KaneNelson
import JL.KaneNelsonMoments
import JL.KaneNelsonCase1
import JL.KaneNelsonUpperTail
import JL.StructuredKaneNelson
import JL.DenseImpossibility
import JL.AsymptoticJL
import JL.AsymptoticKN
import JL.ComposedKNModular
import JL.LNP
import JL.SisFloor
import JL.Bin1CramerChernoff
import JL.ComposedBin1Modular
