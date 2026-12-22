import V87.Blind
import V87.Energy
import V87.Extension
import V87.Asymptotic
import V87.Fold
import V87.Readout
import V87.ReadPrice
import V87.ReadLeak
import V87.Parity
import V87.Width
import V87.Spread
import V87.Latin
import V87.Coupled
import V87.Identification
import V87.Interactions
import Lean

open Lean Elab Command in
set_option maxHeartbeats 16000000 in
run_cmd do
  let env ← getEnv
  let files := env.header.moduleNames.filter fun n => (`V87).isPrefixOf n
  let expected := (← System.FilePath.readDir "V87").filter fun entry =>
    entry.path.extension == some "lean"
  for file in expected do
    let mod := Name.str `V87 (file.path.fileStem.getD "")
    unless files.contains mod do throwError m!"Missing module {mod}"
  logInfo m!"Found {files.size} V87 modules"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`V87).isPrefixOf env.header.moduleNames[idx]! do continue
    match ci with
    | .axiomInfo _ => throwError m!"New axiom {n}"
    | .thmInfo _ =>
      count := count + 1
      for ax in ← Lean.collectAxioms n do
        unless allowed.contains ax do throwError m!"Disallowed {ax} in {n}"
    | _ => pure ()
  if count == 0 then throwError "No V87 theorems found"
  logInfo m!"Audited {count} theorem declarations including generated lemmas"

#check V87.Readings.calibration_iff
#print axioms V87.Readings.calibration_iff
#check V87.lower
#print axioms V87.lower
#check V87.refinement
#print axioms V87.refinement
#check V87.equality
#print axioms V87.equality
#check V87.weighted
#print axioms V87.weighted
#check V87.pinch
#print axioms V87.pinch
#check V87.catSpace
#print axioms V87.catSpace
#check V87.shannon_eq_entropy
#print axioms V87.shannon_eq_entropy
#check V87.reaches
#print axioms V87.reaches
#check V87.lower_unif
#print axioms V87.lower_unif
#check V87.pinch_reaches
#print axioms V87.pinch_reaches
#check V87.Three.no_embedding
#print axioms V87.Three.no_embedding
#check V87.Three.folded_reaches
#print axioms V87.Three.folded_reaches
#check V87.Three.folded_fails
#print axioms V87.Three.folded_fails
#check V87.Wire.lower
#print axioms V87.Wire.lower
#check V87.Wire.defect_lower
#print axioms V87.Wire.defect_lower
#check V87.Wire.defect_zero_iff
#print axioms V87.Wire.defect_zero_iff
#check V87.both
#print axioms V87.both
#check V87.compare
#print axioms V87.compare
#check V87.exact_agreement
#print axioms V87.exact_agreement
#check V87.order
#print axioms V87.order
#check V87.gate
#print axioms V87.gate
#check V87.same_zero
#print axioms V87.same_zero
#check V87.pairing_le
#print axioms V87.pairing_le
#check V87.contraction
#print axioms V87.contraction
#check V87.adelic_ray_bound
#print axioms V87.adelic_ray_bound
#check V87.pairing_info_eq
#print axioms V87.pairing_info_eq
#check V87.Regularization.augmented_iff
#print axioms V87.Regularization.augmented_iff
#check V87.Regularization.budget_lt
#print axioms V87.Regularization.budget_lt
#check V87.cap_iff
#print axioms V87.cap_iff
#check V87.joint_scale
#print axioms V87.joint_scale
#check V87.midpoint_sum
#print axioms V87.midpoint_sum
#check V87.Specializes.exact_iff_bus
#print axioms V87.Specializes.exact_iff_bus
#check V87.Specializes.pairing
#print axioms V87.Specializes.pairing
#check V87.Specializes.compatible
#print axioms V87.Specializes.compatible
#check V87.Compatible.least
#print axioms V87.Compatible.least
#check V87.Compatible.squeeze
#print axioms V87.Compatible.squeeze
#check V87.Compatible.secant
#print axioms V87.Compatible.secant
#check V87.Compatible.test
#print axioms V87.Compatible.test
#check V87.representation
#print axioms V87.representation
#check V87.distance_budget
#print axioms V87.distance_budget
#check V87.reesDistance_eq_iff
#print axioms V87.reesDistance_eq_iff
#check V87.reesDistance_info_eq
#print axioms V87.reesDistance_info_eq
#check V87.rees_budget
#print axioms V87.rees_budget
#check V87.observed_budget
#print axioms V87.observed_budget
#check V87.affine_exact
#print axioms V87.affine_exact
#check V87.recover_rees
#print axioms V87.recover_rees
#check V87.recover_scalar
#print axioms V87.recover_scalar
#check V87.recover_inner
#print axioms V87.recover_inner
#check V87.Rees.bus
#print axioms V87.Rees.bus
#check V87.Rees.specializes
#print axioms V87.Rees.specializes
#check V87.Rees.pairing
#print axioms V87.Rees.pairing
#check V87.Rees.zero_locus
#print axioms V87.Rees.zero_locus
#check V87.Rees.exists_calibration
#print axioms V87.Rees.exists_calibration
#check V87.Rees.signed_comparison
#print axioms V87.Rees.signed_comparison
#check V87.Profiles.upper
#print axioms V87.Profiles.upper
#check V87.Profiles.width
#print axioms V87.Profiles.width
#check V87.Rees.profile_limit
#print axioms V87.Rees.profile_limit
#check V87.Rees.profile_upper
#print axioms V87.Rees.profile_upper
#check V87.Rees.opposite_budget
#print axioms V87.Rees.opposite_budget
#check V87.Profiles.later
#print axioms V87.Profiles.later
#check V87.variation
#print axioms V87.variation
#check V87.Families.wires
#print axioms V87.Families.wires
#check V87.Families.rig
#print axioms V87.Families.rig
#check V87.Families.nice
#print axioms V87.Families.nice
#check V87.Families.saturation
#print axioms V87.Families.saturation
#check V87.Families.swapped_projection
#print axioms V87.Families.swapped_projection
#check V87.Families.motion_lower
#print axioms V87.Families.motion_lower
#check V87.Families.motion_upper
#print axioms V87.Families.motion_upper
#check V87.Families.motion_zero
#print axioms V87.Families.motion_zero
#check V87.Families.at_prime
#print axioms V87.Families.at_prime
#check V87.Families.shift_shift
#print axioms V87.Families.shift_shift
#check V87.Families.shift_speed
#print axioms V87.Families.shift_speed
#check V87.Families.Extension.entropy
#print axioms V87.Families.Extension.entropy
#check V87.Families.Extension.length
#print axioms V87.Families.Extension.length
#check V87.Families.Extension.defect
#print axioms V87.Families.Extension.defect
#check V87.Families.Extension.displacement
#print axioms V87.Families.Extension.displacement
#check V87.Families.Extension.exact_at_prime
#print axioms V87.Families.Extension.exact_at_prime
#check V87.Families.along
#print axioms V87.Families.along
#check V87.Families.Extension.along_iff
#print axioms V87.Families.Extension.along_iff
#check V87.Families.compare_sq
#print axioms V87.Families.compare_sq
#check V87.Families.shear_sq
#print axioms V87.Families.shear_sq
#check V87.Families.order_iff
#print axioms V87.Families.order_iff
#check V87.Families.order_defect
#print axioms V87.Families.order_defect
#check V87.Families.movement_zero
#print axioms V87.Families.movement_zero
#check V87.Families.defect_translate
#print axioms V87.Families.defect_translate
#check V87.Families.constant_zero
#print axioms V87.Families.constant_zero
#check V87.Families.blind
#print axioms V87.Families.blind
#check V87.Sampling.estimate
#print axioms V87.Sampling.estimate
#check V87.Sampling.round
#print axioms V87.Sampling.round
#check V87.Sampling.bounded
#print axioms V87.Sampling.bounded
#check V87.Sampling.experiment
#print axioms V87.Sampling.experiment
#check V87.Fibres.saved_eq
#print axioms V87.Fibres.saved_eq
#check V87.Fibres.at_prime
#print axioms V87.Fibres.at_prime
#check V87.Fibres.in_arena
#print axioms V87.Fibres.in_arena
#check V87.Fibres.nested
#print axioms V87.Fibres.nested
#check V87.Diagonal.weighted
#print axioms V87.Diagonal.weighted
#check V87.Diagonal.formula
#print axioms V87.Diagonal.formula
#check V87.Diagonal.maximum
#print axioms V87.Diagonal.maximum
#check V87.Diagonal.finite
#print axioms V87.Diagonal.finite
#check V87.Diagonal.test_eq
#print axioms V87.Diagonal.test_eq
#check V87.Diagonal.transfer
#print axioms V87.Diagonal.transfer
#check V87.Menu.dual
#print axioms V87.Menu.dual
#check V87.Menu.conserve
#print axioms V87.Menu.conserve
#check V87.Menu.difference
#print axioms V87.Menu.difference
#check V87.Menu.threshold
#print axioms V87.Menu.threshold
#check V87.Menu.sampling_iff
#print axioms V87.Menu.sampling_iff
#check V87.Menu.leakage_bound
#print axioms V87.Menu.leakage_bound
#check V87.Menu.by_price
#print axioms V87.Menu.by_price
#check V87.Menu.by_prime
#print axioms V87.Menu.by_prime
#check V87.Menu.read_leakage
#print axioms V87.Menu.read_leakage
#check V87.Menu.price_leakage
#print axioms V87.Menu.price_leakage

#check V87.Pair.reduce
#print axioms V87.Pair.reduce
#check V87.Pair.value
#print axioms V87.Pair.value
#check V87.Pair.weighted
#print axioms V87.Pair.weighted
#check V87.Pair.arithmetic
#print axioms V87.Pair.arithmetic
#check V87.Pair.free_max
#print axioms V87.Pair.free_max
#check V87.Pair.parity_max
#print axioms V87.Pair.parity_max

#check V87.Triangle.rate
#print axioms V87.Triangle.rate
#check V87.Triangle.triangle_size
#print axioms V87.Triangle.triangle_size
#check V87.Triangle.width_three
#print axioms V87.Triangle.width_three
#check V87.Triangle.match_three
#print axioms V87.Triangle.match_three
#check V87.Spread.half
#print axioms V87.Spread.half
#check V87.Spread.cover
#print axioms V87.Spread.cover
#check V87.Latin.Table.turn
#print axioms V87.Latin.Table.turn
#check V87.Latin.rectangle
#print axioms V87.Latin.rectangle
#check V87.Region.size
#print axioms V87.Region.size
#check V87.Region.duplicate_size
#print axioms V87.Region.duplicate_size
#check V87.FiniteRegion.size
#print axioms V87.FiniteRegion.size
#check V87.FiniteRegion.duplicate_size
#print axioms V87.FiniteRegion.duplicate_size
#check V87.Coupled.distinct
#print axioms V87.Coupled.distinct
#check V87.Coupled.possible
#print axioms V87.Coupled.possible
#check V87.Coupled.determine
#print axioms V87.Coupled.determine
#check V87.Coupled.no_bit
#print axioms V87.Coupled.no_bit
#check V87.Coupled.six
#print axioms V87.Coupled.six
#check V87.Coupled.transfer
#print axioms V87.Coupled.transfer
#check V87.Identification.pairs
#print axioms V87.Identification.pairs
#check V87.Identification.criterion
#print axioms V87.Identification.criterion
#check V87.Interactions.mask
#print axioms V87.Interactions.mask
#check V87.Interactions.diagonal
#print axioms V87.Interactions.diagonal
#check V87.Interactions.agree
#print axioms V87.Interactions.agree
