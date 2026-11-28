import MixedLoewner
import Lean.Util.CollectAxioms

/-! Audit every project theorem by its defining module, including private
lemmas and generated theorems. Share the visited set across the dependency
traversal. An unproved placeholder introduces sorryAx and fails the audit. -/

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if ci.isTheorem && (`MixedLoewner).isPrefixOf env.header.moduleNames[idx.toNat]! then
        names := names.push n
  unless names.size > 0 do throwError "No project theorems were imported."
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom dependency: {ax}"
  logInfo m!"Audited {names.size} project theorem declarations and all of their transitive dependencies."
  logInfo m!"Transitive axiom dependencies: {st.axioms}"

open Lean in
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let modules := env.header.moduleNames.filter (fun m => (`MixedLoewner).isPrefixOf m && m != `MixedLoewner)
  let sources ← ("MixedLoewner" : System.FilePath).readDir
  let sourceNames := sources.filterMap fun entry => do
    guard (entry.path.extension == some "lean")
    let stem ← entry.path.fileStem
    return Name.str `MixedLoewner stem
  for mod in sourceNames do
    unless modules.contains mod do throwError "Source module missing from audit: {mod}"
  unless modules.size == sourceNames.size do throwError "Imported and on-disk module counts differ"
  logInfo m!"Imported {modules.size} MixedLoewner content modules."
  -- Include every kernel-safe project declaration, including all generated
  -- safe declarations. The executable compiler also emits unsafe auxiliaries.
  for (n, ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if (`MixedLoewner).isPrefixOf env.header.moduleNames[idx.toNat]! && !ci.isUnsafe then
        names := names.push n
  unless names.size > 0 do throwError "No project declarations were imported."
  let (_, st) := ((names.forM CollectAxioms.collect).run env).run {}
  for ax in st.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom dependency: {ax}"
  logInfo m!"Audited {names.size} kernel-safe project declarations and all their transitive dependencies."
  logInfo m!"Transitive axiom dependencies for that extended set: {st.axioms}"

#check MixedLoewner.Analytic.MixedIndexBound
#check MixedLoewner.Analytic.mixed_of_geometric
#check MixedLoewner.Analytic.pure_of_mixed
#check MixedLoewner.Analytic.mixed_realPart_index
#check MixedLoewner.Analytic.exists_unique_mixed_localIndex
#check MixedLoewner.Analytic.analytic_mixed_bound_of_nonsingular_zero
#print axioms MixedLoewner.Analytic.mixed_of_geometric
#print axioms MixedLoewner.Analytic.mixed_realPart_index

#check MixedLoewner.Analytic.analytic_index_interval
#check MixedLoewner.Analytic.analytic_index_bounds_by_output_order
#check MixedLoewner.Analytic.mixed_bound_of_output_order
#check MixedLoewner.Analytic.mixed_of_exceptionalGeometry
#check MixedLoewner.Analytic.repeatedFactor_of_pure
#check MixedLoewner.Analytic.mixedIndexBound_iff_polynomial_of_power_lower
#print axioms MixedLoewner.Analytic.analytic_index_interval
#print axioms MixedLoewner.Analytic.mixed_of_exceptionalGeometry

#check MixedLoewner.Analytic.mixed_bound_of_effective_degree_le_two_order
#check MixedLoewner.Analytic.angular_correction

#check MixedLoewner.Analytic.exists_unique_effectiveDegree

#check MixedLoewner.NewtonPuiseux.convergent_puiseux_factorization
#check MixedLoewner.Analytic.germ_puiseux_unit_factorization
#check MixedLoewner.Analytic.isolated_power_lower
#check MixedLoewner.Analytic.exists_index_preserving_polynomial
#check MixedLoewner.Analytic.analytic_mixed_iff_polynomial
#check MixedLoewner.CartesianPolynomial.analytic_mixed_iff_finite_disk
#check MixedLoewner.Analytic.mixedIndexBound_iff_polynomialPacketBound
#check MixedLoewner.Analytic.analytic_packet_formula_at
#check MixedLoewner.Analytic.slope_chart_charge
#check MixedLoewner.Characteristic.mixed_characteristic_data
#check MixedLoewner.RamifiedTrace.physical_mixed_kernel
#check MixedLoewner.RamifiedTrace.physical_descendant_comparison
#print axioms MixedLoewner.Analytic.analytic_mixed_iff_polynomial
#print axioms MixedLoewner.CartesianPolynomial.analytic_mixed_iff_finite_disk

#check MixedLoewner.Analytic.Radial.radial_mixed_index
#check MixedLoewner.Analytic.straight_ray_packet_identity
#check MixedLoewner.Analytic.global_straight_ray_formula

#check MixedLoewner.Characteristic.CharacteristicData.mixed_operator
#check MixedLoewner.Analytic.index_bound_iff_straight_charges

#check MixedLoewner.Characteristic.mixed_characteristic_index
#check MixedLoewner.Characteristic.admissible_input_rows
#check MixedLoewner.Analytic.straight_ray_packet_with_coefficient

#check MixedLoewner.Analytic.single_factor_index_bound
#check MixedLoewner.Analytic.mixed_bound_of_length_one
#check MixedLoewner.Analytic.Gradient.analytic_criticalSign
#check MixedLoewner.SlopeOperator.physical_global_angular_chain
#check MixedLoewner.SlopeOperator.physical_periodic_profiles
#check MixedLoewner.Crossings.SeamedChain.winding_bound
#check MixedLoewner.AngularSubresultant.PeriodicChainFunctions.shifted_winding_bound_of_input
#check MixedLoewner.PuiseuxSheets.eventually_physical_ray_bound
#check MixedLoewner.PuiseuxSheets.single_factor_sector_bound
#check MixedLoewner.RamifiedTrace.terminal_signed_modes
#check MixedLoewner.RamifiedTrace.raw_chart_m5
#check MixedLoewner.Characteristic.raw_first_shear_global
#check MixedLoewner.PuiseuxSheets.MeasuredChart.tied_measured
#print axioms MixedLoewner.Analytic.single_factor_index_bound
#print axioms MixedLoewner.SlopeOperator.physical_global_angular_chain
#print axioms MixedLoewner.Crossings.SeamedChain.winding_bound
#check MixedLoewner.Analytic.Gradient.single_factor_half_branches
#check MixedLoewner.SlopeOperator.homogeneous_mixed_bound
#check MixedLoewner.SlopeOperator.regular_effective_index_iff
#check MixedLoewner.SlopeOperator.singular_physical_winding
#check MixedLoewner.Analytic.analytic_projective_tangent_bound
#check MixedLoewner.Analytic.analytic_projective_packet_bound
#check MixedLoewner.Analytic.mixed_bound_of_tangent_orders_le_twice
#check MixedLoewner.PuiseuxSheets.sector_bound_of_mass_succ
#print axioms MixedLoewner.Analytic.analytic_projective_tangent_bound
#print axioms MixedLoewner.Analytic.analytic_projective_packet_bound
#print axioms MixedLoewner.Analytic.Gradient.single_factor_half_branches
#print axioms MixedLoewner.SlopeOperator.homogeneous_mixed_bound

#check MixedLoewner.PuiseuxSheets.sector_bound_of_all_real_input
#print axioms MixedLoewner.PuiseuxSheets.sector_bound_of_all_real_input

#print axioms MixedLoewner.Analytic.Gradient.LevelHalfBranches.componentEquiv

#check MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherAlgebraicOrientationBound
#print axioms MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherAlgebraicOrientationBound
#check MixedLoewner.Characteristic.mixed_bound_of_bounded_effective_input
#print axioms MixedLoewner.Characteristic.mixed_bound_of_bounded_effective_input
#check MixedLoewner.Characteristic.mixed_order_three_of_tangent_multiplicity_le_seven
#print axioms MixedLoewner.Characteristic.mixed_order_three_of_tangent_multiplicity_le_seven
#check MixedLoewner.Characteristic.analytic_failure_has_higher_exit
#print axioms MixedLoewner.Characteristic.analytic_failure_has_higher_exit
#check MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedExteriorBound
#print axioms MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedExteriorBound
#check MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedFiberBound
#print axioms MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedFiberBound
#check MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedMonicAlgebraBound
#print axioms MixedLoewner.HarmonicTail.mixedIndexBound_iff_higherNormalizedMonicAlgebraBound
#check MixedLoewner.HarmonicTail.ncard_normalized_tail_fiber_le
#print axioms MixedLoewner.HarmonicTail.ncard_normalized_tail_fiber_le
#check MixedLoewner.Analytic.mixed_bound_of_fractional_growth
#print axioms MixedLoewner.Analytic.mixed_bound_of_fractional_growth
#check MixedLoewner.Characteristic.mixed_index_bound_order_two
#print axioms MixedLoewner.Characteristic.mixed_index_bound_order_two
#check MixedLoewner.Characteristic.excess_sector_of_bad_index
#print axioms MixedLoewner.Characteristic.excess_sector_of_bad_index
#check MixedLoewner.Analytic.positive_mixed_index_bound_order_two
#print axioms MixedLoewner.Analytic.positive_mixed_index_bound_order_two
#check MixedLoewner.PuiseuxSheets.sector_bound_order_two
#print axioms MixedLoewner.PuiseuxSheets.sector_bound_order_two
#check MixedLoewner.Analytic.mixed_bound_of_higher_transverse_tangents
#print axioms MixedLoewner.Analytic.mixed_bound_of_higher_transverse_tangents
#check MixedLoewner.Analytic.mixed_bound_of_one_order_growth
#print axioms MixedLoewner.Analytic.mixed_bound_of_one_order_growth
#check MixedLoewner.Analytic.radial_power_attains_lower_bound
#print axioms MixedLoewner.Analytic.radial_power_attains_lower_bound
#check MixedLoewner.HarmonicTail.mixedIndexBound_iff_finiteAlgebraIndexBound
#print axioms MixedLoewner.HarmonicTail.mixedIndexBound_iff_finiteAlgebraIndexBound
#check MixedLoewner.CartesianPolynomial.mixedIndexBound_iff_wirtingerRegularFiberBound
#print axioms MixedLoewner.CartesianPolynomial.mixedIndexBound_iff_wirtingerRegularFiberBound
#check MixedLoewner.Characteristic.order_three_analytic_obstruction
#print axioms MixedLoewner.Characteristic.order_three_analytic_obstruction
#check MixedLoewner.Characteristic.mixed_order_three_of_effective_degree_le_seven
#print axioms MixedLoewner.Characteristic.mixed_order_three_of_effective_degree_le_seven
