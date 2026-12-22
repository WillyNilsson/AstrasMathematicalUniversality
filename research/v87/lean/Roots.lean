import Theorems.Abc
import Theorems.Riemann
import Lean

/-!
Test whether the compiled proofs use the stated comparison ingredients.
Walk constants of proof and definition bodies. Imports and the names of
declarations that occur only in their statements do not count as edges.
A path records use in this proof, not mathematical necessity.
-/

#check Theorems.abc
#check Theorems.riemannHypothesis
#print axioms Theorems.abc
#print axioms Theorems.riemannHypothesis

open Lean Elab Command in
set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let targets := #[`PlaneNet.hasNonTreeFunctional, `Tensor.exists_obeysLiouville,
    `Gaussian.LocalLogVolumeFamily.nonempty, `AdelicModel.nonempty,
    `ModP.exists_spectralMeasure, `ModP.norm_info_sq, `ModP.dist_info_sq_le,
    `ModP.norm_infoComp_sq, `ModP.inner_infoComp_one, `FiltrationCone.reduce_info,
    `FiltrationCone.isConeEmbedding_reduce, `FiltrationCone.lipschitzHeight_info,
    `FiltrationCone.IsPeriodSum.hasFullNorm_hom, `IsDedekindDomain.HeightOneSpectrum.red_info,
    `Tensor.GeodesicFunctional.ghzRateOn_add, `Gaussian.Layout.size_indexed,
    `Gaussian.Layout.size_refineByFibres_le_mul_exp_sub, `Gaussian.Layout.size_mul_size_le_twisted,
    `Tensor.GeodesicFunctional.two_mul_ghzRateOn_triangle_le]
  for root in #[`Theorems.abc, `Theorems.riemannHypothesis] do
    for ax in ← Lean.collectAxioms root do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Disallowed {ax} in {root}"
    let mut queue := #[(root, [root])]
    let mut seen : NameSet := {}
    seen := seen.insert root
    let mut i := 0
    while i < queue.size do
      let (name, path) := queue[i]!
      i := i + 1
      if targets.contains name then
        logInfo m!"{root} reaches {name} via {path.length-1} edges"
        if name == `ModP.norm_info_sq || name == `IsDedekindDomain.HeightOneSpectrum.red_info ||
            name == `Gaussian.Layout.size_mul_size_le_twisted then
          logInfo m!"{String.intercalate " → " (path.reverse.map toString)}"
      let some ci := env.find? name | continue
      let some body := ci.value? (allowOpaque := true) | continue
      for dep in body.getUsedConstants do
        if seen.contains dep then continue
        let some idx := env.getModuleIdxFor? dep | continue
        let mod := env.header.moduleNames[idx]!
        unless #[`New, `Lib, `Definitions, `Theorems].any (·.isPrefixOf mod) do continue
        seen := seen.insert dep
        queue := queue.push (dep, dep :: path)
    for target in targets do
      unless seen.contains target do throwError m!"{root} does not reach {target}"
    logInfo m!"{root} reached all {targets.size} checkpoints"
