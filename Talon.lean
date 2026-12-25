/-
Copyright (c) 2026. Released under Apache 2.0 license.
talon-lean: formal verification of the lattice Johnson–Lindenstrauss projection lemmas.

Public umbrella. Imports the stable model + the two route statements + the analytic hypotheses and
the regime tag. Does NOT import `Talon.Research`, `Talon.Examples`, or `Talon.Tests` (separate libraries,
built in CI but excluded here so downstream `import Talon` stays lean).
-/
import Talon.Defs
import Talon.Regime
import Talon.Analytic.BerryEsseen
import Talon.Analytic.BlockIndep
import Talon.Analytic.ChiCharFun
import Talon.Analytic.CombReduction
import Talon.Analytic.FejerSmallBall
import Talon.Analytic.GaussianSmallBall
import Talon.Analytic.ChiSquared
import Talon.Analytic.SubExponential
import Talon.RoKoko
import Talon.Case3
import Talon.Case3Fourier
import Talon.KaneNelson
import Talon.KaneNelsonMoments
import Talon.KaneNelsonCase1
import Talon.KaneNelsonUpperTail
import Talon.StructuredKaneNelson
import Talon.DenseImpossibility
import Talon.AsymptoticJL
import Talon.AsymptoticKN
import Talon.ComposedKNModular
import Talon.LNP
import Talon.SisFloor
import Talon.Bin1CramerChernoff
import Talon.ComposedBin1Modular
