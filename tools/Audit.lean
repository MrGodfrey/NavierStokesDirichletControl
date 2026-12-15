import Lean
import NavierStokes

/-!
Audit every constant in the project modules reached by the root import.
This checks kernel dependencies. The independent review of statements is separate.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    if (`NavierStokes).isPrefixOf mod then
      let decls := env.header.moduleData[i]!.constants
      for decl in decls do
        let axs ← collectAxioms decl.name
        let extra := axs.filter (fun ax => !allowed.contains ax)
        unless extra.isEmpty do
          throwError "{decl.name} in {mod} depends on {extra}"
        if decl.isTheorem then
          count := count + 1
      IO.println s!"checked-module {mod}"
  if count == 0 then
    throwError "no project theorems imported"
  IO.println s!"checked {count} theorem declarations, including generated auxiliaries"

#check NavierStokes.Iteration.chain
#print axioms NavierStokes.Iteration.chain

#check NavierStokes.Iteration.cancel_traces
#print axioms NavierStokes.Iteration.cancel_traces

#check NavierStokes.Control.switch_parameters
#print axioms NavierStokes.Control.switch_parameters
#print axioms NavierStokes.Stress.horizontal_stress_of_box
#print axioms NavierStokes.Stress.Planar.horizontal_stress
#print axioms NavierStokes.Stress.spatial_leading
#print axioms NavierStokes.Stress.Planar.planar_leading
#print axioms NavierStokes.Stress.wave_balance
#print axioms NavierStokes.Stress.remainder_bound
#print axioms NavierStokes.Energy.scaled_square_growth
#print axioms NavierStokes.Energy.weighted_growth
#print axioms NavierStokes.Energy.barrier_threshold
#print axioms NavierStokes.Control.prescribed_time
#print axioms NavierStokes.Control.density_with_trace
#print axioms NavierStokes.Energy.stability_by_increments
#print axioms NavierStokes.Energy.modified_energy_integrated
#print axioms NavierStokes.Energy.uniform_h1_integrated
#print axioms NavierStokes.Energy.terminal_h1_integrated
#print axioms NavierStokes.Control.traceSwitch_of_ramp_hold
#print axioms NavierStokes.Energy.countable_bad_good_times
#print axioms NavierStokes.Layers.separated_frequency_sum
#print axioms NavierStokes.Stress.sqrt_leading
#print axioms NavierStokes.Stress.External.external_moments
#print axioms NavierStokes.Iteration.schedule_exists
#print axioms NavierStokes.Iteration.Schedule.run
#print axioms NavierStokes.Iteration.Schedule.hasSum_of_bound
#print axioms NavierStokes.Stress.potential_growth
#print axioms NavierStokes.Stress.External.stable_of_surjective
#print axioms NavierStokes.Control.traceSwitch_of_single_interval
#print axioms NavierStokes.Energy.tendsto_galerkin_comp
#print axioms NavierStokes.Domain.toDistribution_injective
#print axioms NavierStokes.Domain.HasGrad.unique
#print axioms NavierStokes.Energy.strong_ae
#print axioms NavierStokes.Control.goodTimeLowerBound_integral
#print axioms NavierStokes.Energy.modifiedEnergy_cancellation
#print axioms NavierStokes.Energy.remainder_bounds_primitive
#print axioms NavierStokes.Energy.remainder_bounds
#print axioms NavierStokes.Iteration.Schedule.glue
#print axioms NavierStokes.Iteration.Mode.collect_small
#print axioms NavierStokes.Stress.compactStress_two
#print axioms NavierStokes.Stress.compactStress_three
#print axioms NavierStokes.Stress.StressFamily.Valid.uniform_scaled_mode
#print axioms NavierStokes.Stress.Torque.Surface.cancel_scaled_integral
#check NavierStokes.Targets.BoundaryTracking
#check NavierStokes.Targets.BoundaryDensity
#check NavierStokes.Targets.InteriorTracking
#check NavierStokes.Targets.InteriorDensity
#print axioms NavierStokes.Domain.gradientGraph_isClosed
#print axioms NavierStokes.Domain.H10.zero_trace
#print axioms NavierStokes.Domain.LerayHopf.eq_zero_of_initial_zero
#print axioms NavierStokes.Domain.normalControlled_zero
#print axioms NavierStokes.Domain.Free.track_from_initial
#print axioms NavierStokes.Energy.small_mixed_correction
#print axioms NavierStokes.Iteration.Schedule.continuous_paste
#print axioms NavierStokes.Iteration.Schedule.integration_by_parts
#print axioms NavierStokes.Stress.BoxAxis.Fits.fundamental
#print axioms NavierStokes.Domain.IsPatch.surface_pos
#print axioms NavierStokes.Domain.smoothV_variational
#print axioms NavierStokes.Domain.LerayHopf.strong_ae
#print axioms NavierStokes.Domain.Momentum.restrict
#print axioms NavierStokes.Domain.Free.restart
#print axioms NavierStokes.Domain.NormalControlled.initial_mem_closure
#print axioms NavierStokes.Domain.Free.asNormal
#print axioms NavierStokes.Stress.BoxSystem.balance_three
#print axioms NavierStokes.Stress.External.finite_moment_data
#print axioms NavierStokes.Domain.surface_finite
#print axioms NavierStokes.Targets.BoundaryTracking.short
#print axioms NavierStokes.Targets.BoundaryTracking.normal_dense
#print axioms NavierStokes.Targets.InteriorTracking.dense
#print axioms NavierStokes.Energy.Galerkin.projectH_comp_tendsto
#print axioms NavierStokes.Stress.SmoothKernel.compact_annihilator
#print axioms NavierStokes.Domain.finite_wall_boxes
#print axioms NavierStokes.Domain.translation_V
#print axioms NavierStokes.Domain.poincare_V
#print axioms NavierStokes.Domain.load_approx
#print axioms NavierStokes.Domain.RawEnergy.prefix
#print axioms NavierStokes.Energy.Galerkin.stiffnessH_test
#print axioms NavierStokes.Stress.BoxVolume.compactstress
#print axioms NavierStokes.Stress.HarmonicJet.annihilator
#print axioms NavierStokes.Domain.VEmbed_isCompactOperator
#print axioms NavierStokes.Domain.trace_energy_estimate
#print axioms NavierStokes.Domain.projection_work
#print axioms NavierStokes.Domain.RampSolutions.switch
#print axioms NavierStokes.Targets.boundaryDensity_of_tracking
#print axioms NavierStokes.Energy.Galerkin.Dynamics.Regular.viscous_solve
#print axioms NavierStokes.Stress.HarmonicJet.exists_weighted_test
#print axioms NavierStokes.Domain.LerayHopf.congr_force
#print axioms NavierStokes.Domain.LerayHopf.initial_free
#print axioms NavierStokes.Targets.InteriorTracking.localFreeOnV
#print axioms NavierStokes.Stress.HarmonicJet.exists_surface_trace
#print axioms NavierStokes.Domain.HasTrace.unique
#print axioms NavierStokes.Domain.VEmbedFour_isCompactOperator
#print axioms NavierStokes.Energy.Galerkin.stage_balance
#print axioms NavierStokes.Stress.External.wall_cone_data
#print axioms NavierStokes.Pressure.convCLM_energy
#print axioms NavierStokes.Pressure.transfers_connected
#print axioms NavierStokes.Pressure.divergence_inverse
#print axioms NavierStokes.Pressure.pressure_iff
#print axioms NavierStokes.Domain.closure_smoothJets
#print axioms NavierStokes.Domain.hasTrace_iff_traceMap
#print axioms NavierStokes.Domain.trilinear_dual_tendsto
#print axioms NavierStokes.Domain.trialDatum_tendsto
#print axioms NavierStokes.Pressure.momentum_iff
#print axioms NavierStokes.Pressure.testPair_continuous
#print axioms NavierStokes.Pressure.remove_interface
#print axioms NavierStokes.Stress.External.finite_wall_selection
#print axioms NavierStokes.Domain.Momentum.of_sides
#print axioms NavierStokes.Domain.LerayHopf.join
#print axioms NavierStokes.Domain.NormalControlled.join
#print axioms NavierStokes.Domain.normalReach_composes
#print axioms NavierStokes.Domain.interiorReach_composes
#print axioms NavierStokes.Targets.interiorDensity_of_tracking
#print axioms NavierStokes.Targets.boundaryDensity_of_tracking_and_ramp
#print axioms NavierStokes.Domain.InwardFlow.eventually_mapsTo
#print axioms NavierStokes.Domain.schurCLM_norm
#print axioms NavierStokes.Domain.solveFree
#print axioms NavierStokes.Domain.free_balance
#print axioms NavierStokes.Domain.trilinear_path_tendsto
#print axioms NavierStokes.Domain.closure_smoothSolenoidal_eq_H
#print axioms NavierStokes.Domain.closure_V_eq_H
#print axioms NavierStokes.Domain.sobolev_four_H1
#print axioms NavierStokes.Domain.normalLift_trace
#print axioms NavierStokes.Pressure.GraphWeak.momentum_body
#print axioms NavierStokes.Domain.free_approximation
#print axioms NavierStokes.Domain.return_coercive
#print axioms NavierStokes.Energy.WeakL2.dissipation_liminf
#print axioms NavierStokes.Stress.External.Rigid.finite_selection
#print axioms NavierStokes.Stress.External.Rigid.generator
#print axioms NavierStokes.Energy.integrated_weak
#print axioms NavierStokes.Domain.LerayHopf.initial_return
#print axioms NavierStokes.Domain.LocalFreeOnV.recover
#print axioms NavierStokes.Domain.free_subsequence
#print axioms NavierStokes.Domain.free_limit_energy
#print axioms NavierStokes.Pressure.GraphWeak.lerayHopf_of_graph_body
#print axioms NavierStokes.Domain.ramp_normalControlled
#print axioms NavierStokes.Area.integral_surface
#print axioms NavierStokes.Domain.Gauss.Graph.direction
#print axioms NavierStokes.Domain.closure_smoothSolenoidalJets_eq_VGraph
#print axioms NavierStokes.Domain.LerayHopf.early_H1
#print axioms NavierStokes.Targets.InteriorTracking.density
#print axioms NavierStokes.Domain.VNormal_flux
#print axioms NavierStokes.Pressure.LiftWeak.normalControlled
#print axioms NavierStokes.Domain.solveDrift
#print axioms NavierStokes.Domain.variable_subsequence
#print axioms NavierStokes.Domain.graphWeak_projected_limit
#print axioms NavierStokes.Domain.exists_lerayHopf_body
#print axioms NavierStokes.Domain.exists_lerayHopf_zero
#print axioms NavierStokes.Domain.localFreeOnV
#print axioms NavierStokes.Domain.VariableLimit.graphSolution
#print axioms NavierStokes.Domain.TangentOperator.closure_VNormal_eq_L2Gamma
#print axioms NavierStokes.Domain.exists_lerayHopf
#print axioms NavierStokes.Domain.initialH1Recovery
#print axioms NavierStokes.Domain.driftForce_bound
#print axioms NavierStokes.Domain.GraphEnergyFrom.rawEnergy
#print axioms NavierStokes.Domain.solveDrift_global
#print axioms NavierStokes.Domain.closure_VNormal_eq_L2Gamma
#print axioms NavierStokes.Domain.normalEmbedFour_isCompactOperator
#print axioms NavierStokes.Domain.mixed_normalControlled
#print axioms NavierStokes.Domain.HasGrad.constant_of_zero
#print axioms NavierStokes.Domain.rampSolutions
#print axioms NavierStokes.Targets.BoundaryTracking.density
#print axioms NavierStokes.Domain.mixed_approximation
#print axioms NavierStokes.Domain.NormalLimit.strong_ae
#print axioms NavierStokes.Domain.normal_subsequence
#print axioms NavierStokes.Domain.NormalLimit.fullWeak
#print axioms NavierStokes.Domain.exists_mixed
#print axioms NavierStokes.Domain.reach_normal
#print axioms NavierStokes.Iteration.Schedule.interior
#print axioms NavierStokes.Domain.neumann_weak
#print axioms NavierStokes.Domain.prepare_normal
#print axioms NavierStokes.Targets.boundaryTracking_iff_prepared
#print axioms NavierStokes.Targets.interiorTracking_iff_prepared
#print axioms NavierStokes.Iteration.GainRule.interior
#print axioms NavierStokes.Iteration.GainRule.normal
#print axioms NavierStokes.Domain.wallMotion_exists
#print axioms NavierStokes.Domain.GradTower.exists_smoothOn
#print axioms NavierStokes.Domain.interiorFromV_of_window
#print axioms NavierStokes.Domain.boundaryFromV_of_window
#print axioms NavierStokes.Stokes.solve
#print axioms NavierStokes.Stokes.StrongSolution.maximal
#print axioms NavierStokes.Stokes.StrongSolution.unique
#print axioms NavierStokes.Domain.LerayHopf.eq_strong
#print axioms NavierStokes.Domain.Free.restart_unique_strong
#print axioms NavierStokes.Domain.h10_iff_zero_trace
#print axioms NavierStokes.Domain.exists_motion
#print axioms NavierStokes.Domain.neumann_smoothOn
#print axioms NavierStokes.Domain.neumann_h2
#print axioms NavierStokes.Potential.harmonicContinuation
#print axioms NavierStokes.Potential.point_surjective
#print axioms NavierStokes.Domain.IsInteriorControl.spatialWeight
#print axioms NavierStokes.Observability.remove_weights
#print axioms NavierStokes.Domain.runge_point
#print axioms NavierStokes.Linear.solve
#print axioms NavierStokes.Linear.Solution.unique
#print axioms NavierStokes.Linear.Solution.mass_energy
#print axioms NavierStokes.Linear.Dual.pairing
#print axioms NavierStokes.Linear.null_control
#print axioms NavierStokes.Domain.recoverPressure_spec
#print axioms NavierStokes.Domain.stokesSolve_h2
#print axioms NavierStokes.Domain.stokesSolve_smoothOn
#print axioms NavierStokes.Strong.Relative.local_solver
#print axioms NavierStokes.Strong.StokesH2.regular
#print axioms NavierStokes.Domain.runge_wall
#print axioms NavierStokes.Domain.wallCk_eq_controlled
#print axioms NavierStokes.Domain.potential_field_at
#print axioms NavierStokes.Domain.WallEvolution.returnMotion
#print axioms NavierStokes.Observability.Heat.weighted_heat
#print axioms NavierStokes.Domain.wallEvolution
#print axioms NavierStokes.Strong.free_regular
#print axioms NavierStokes.Observability.Heat.SpatialBounds.carleman_interval
#print axioms NavierStokes.Domain.returnMotion
#print axioms NavierStokes.Domain.WeightedObservation.control
#print axioms NavierStokes.Domain.High.Reg.bounded
#print axioms NavierStokes.Domain.highConvection
#print axioms NavierStokes.Domain.stokesSolve_reg
#print axioms NavierStokes.Strong.regular_window
#print axioms NavierStokes.Domain.NormalGain.prepared
#print axioms NavierStokes.Domain.ScalarGain.prepared
#print axioms NavierStokes.Domain.IsWallField.smooth_evolve
#print axioms NavierStokes.Observability.Heat.SpatialBounds.original_estimate
#print axioms NavierStokes.Linear.response_invertible
#print axioms NavierStokes.Linear.Solution.time_smooth
#print axioms NavierStokes.Linear.Background.dual
#print axioms NavierStokes.Linear.Background.linearizes
#print axioms NavierStokes.Linear.Background.classical
#print axioms NavierStokes.Linear.Background.smooth_solution
#print axioms NavierStokes.Strong.Perturbation.error_bound
#print axioms NavierStokes.Domain.TubeWidth.div_piola
#print axioms NavierStokes.Domain.synthesis
#print axioms NavierStokes.Domain.extend_cylinder
#print axioms NavierStokes.Observability.Heat.SpatialBounds.WallJet.elliptic
#print axioms NavierStokes.Linear.Weighted.pair_of_solution
#print axioms NavierStokes.Linear.Weighted.Pair.estimate
#print axioms NavierStokes.Linear.Observes.supported
#print axioms NavierStokes.Domain.Enlargement.restrict_leray_extend
#print axioms NavierStokes.Strong.Perturbation.terminal
#print axioms NavierStokes.Domain.ReturnMotion.Material.v_initial
#print axioms NavierStokes.Stress.External.Rigid.scalarcone
#print axioms NavierStokes.Observability.Heat.pressure_transfer
#print axioms NavierStokes.Linear.Background.weighted
#print axioms NavierStokes.Linear.Weighted.spatial
#print axioms NavierStokes.Strong.pressureField_time_ae
#print axioms NavierStokes.Linear.Supported.smooth
#print axioms NavierStokes.Linear.time_jet_bound
#print axioms NavierStokes.Observability.Heat.Slab.local_control
#print axioms NavierStokes.Domain.ReturnMotion.Material.resref
#print axioms NavierStokes.Domain.TailProfile.ofField_corrected
#print axioms NavierStokes.Stress.External.Rigid.torquewave
#print axioms NavierStokes.Remainder.Evolution.join
#print axioms NavierStokes.Linear.adjoint_field_bound
#print axioms NavierStokes.Layers.Cell.solvable_iff
#print axioms NavierStokes.Observability.Heat.slab_estimate
#print axioms NavierStokes.Stress.Line.momentfields
#print axioms NavierStokes.Remainder.continue_of_bound
#print axioms NavierStokes.Remainder.slow_existence
#print axioms NavierStokes.Remainder.FastBounds.mass
#print axioms NavierStokes.Remainder.Dominated.terminal
#print axioms NavierStokes.Remainder.fast_existence
#print axioms NavierStokes.Linear.profile_cost
#print axioms NavierStokes.Linear.Background.drift_pair
#print axioms NavierStokes.Observability.Heat.terminal_observation
#print axioms NavierStokes.Observability.Heat.uniform_support
#print axioms NavierStokes.Remainder.small_existence
#print axioms NavierStokes.Linear.Boundary.corrected
#print axioms NavierStokes.Domain.hardy_exists
#print axioms NavierStokes.Remainder.forward_bound
#print axioms NavierStokes.Remainder.elliptic_adjoint
#print axioms NavierStokes.Remainder.SmoothBalance.correct
#print axioms NavierStokes.Remainder.small_drive
#print axioms NavierStokes.Remainder.Evolution.time_smooth
#print axioms NavierStokes.Strong.Solution.body_smooth
#print axioms NavierStokes.Domain.ApproxSlow.solution
#print axioms NavierStokes.Domain.ShortDrive.prescribed
#print axioms NavierStokes.Linear.smooth_interior
#print axioms NavierStokes.Linear.Boundary.smooth_local
#print axioms NavierStokes.Stress.Osc.Budget.weighted
#print axioms NavierStokes.Domain.slowFlow
#print axioms NavierStokes.Layers.small_response
#print axioms NavierStokes.Layers.complex_response
#print axioms NavierStokes.Domain.SlipFamily.fastLayer_bounds
#print axioms NavierStokes.Strong.Realizes.conservative
#print axioms NavierStokes.Remainder.Rapid.fast
#print axioms NavierStokes.Remainder.rapid_correction
#print axioms NavierStokes.Remainder.rapid_drive
#print axioms NavierStokes.Domain.BuildsLayers.short_drive
#print axioms NavierStokes.Stress.Osc.horizontal_entry
#print axioms NavierStokes.Stress.Rotation.vertical_entry
#print axioms NavierStokes.Linear.Smoothing.normalized_moments
#print axioms NavierStokes.Linear.Smoothing.wave_gain
#print axioms NavierStokes.Domain.layer_norms
#print axioms NavierStokes.Remainder.Evolution.normal
#print axioms NavierStokes.Remainder.rapid_wall
#print axioms NavierStokes.Linear.Smoothing.planar_rule
#print axioms NavierStokes.Linear.Smoothing.planar_prepared
#print axioms NavierStokes.Linear.Boundary.Entry.smooth_entry
#print axioms NavierStokes.Layers.OuterResponse.rapid_family
#print axioms NavierStokes.Domain.innerConstruction
#print axioms NavierStokes.Domain.buildsLayers
#print axioms NavierStokes.Domain.layerDrives
#print axioms NavierStokes.Targets.interiorTracking_of_axes
#print axioms NavierStokes.Harmonic.Work.bounds
#print axioms NavierStokes.Harmonic.Primitive.estimate
#print axioms NavierStokes.Domain.vector_steering
#print axioms NavierStokes.Stress.Rotation.spin_reduction
#print axioms NavierStokes.Domain.scalar_entry
#print axioms NavierStokes.Domain.scalar_reach_near
#print axioms NavierStokes.Harmonic.static
#check (NavierStokes.interiorDensity : NavierStokes.Targets.InteriorDensity)
#print NavierStokes.Targets.InteriorDensity
#print NavierStokes.Domain.InteriorApproximation
#print axioms NavierStokes.interiorDensity
#print axioms NavierStokes.Harmonic.planar_gap
#print axioms NavierStokes.planarTracking
#print axioms NavierStokes.Three.normalized_data
#print axioms NavierStokes.Harmonic.exterior_comparison
#print axioms NavierStokes.Harmonic.spatial_gap
#check (NavierStokes.interiorTracking : NavierStokes.Targets.InteriorTracking)
#print NavierStokes.Targets.InteriorTracking
#print NavierStokes.Domain.Free
#print axioms NavierStokes.interiorTracking
#print axioms NavierStokes.Examples.literal
#print axioms NavierStokes.Examples.strict_test
#print axioms NavierStokes.BoundaryDirection.Patch.linear_step
#print axioms NavierStokes.Linear.Boundary.trial_state
#print axioms NavierStokes.Linear.Boundary.trial_momentum
#print axioms NavierStokes.Linear.Boundary.raw_correction
#print axioms NavierStokes.BoundaryDirection.Patch.scalar_step
#print axioms NavierStokes.BoundaryDirection.Blocks.inner_order
#print axioms NavierStokes.BoundaryDirection.Blocks.rapid
#print axioms NavierStokes.Linear.Boundary.normal_step_of_trial
#print axioms NavierStokes.Linear.Boundary.NormalStep.wallEquation
#print axioms NavierStokes.Linear.Boundary.reference
#print axioms NavierStokes.Linear.Boundary.wall_budget
#print axioms NavierStokes.Linear.Boundary.WaveSupply.step
#print axioms NavierStokes.Linear.Boundary.normal_prepared
#print axioms NavierStokes.BoundaryDirection.Blocks.linear_residual
#print axioms NavierStokes.BoundaryDirection.Blocks.wave_bounds
#print axioms NavierStokes.BoundaryDirection.SlowSolution.fixed
#print axioms NavierStokes.BoundaryDirection.Patch.margin_transfer
#print axioms NavierStokes.BoundaryDirection.Patch.wave_supply
#check (NavierStokes.boundaryTracking : NavierStokes.Targets.BoundaryTracking)
#check (NavierStokes.boundaryDensity : NavierStokes.Targets.BoundaryDensity)
#print NavierStokes.Targets.BoundaryTracking
#print NavierStokes.Targets.BoundaryDensity
#print NavierStokes.Domain.BoundaryApproximation
#print NavierStokes.Domain.NormalControlled
#print NavierStokes.Domain.WeakControlled
#print NavierStokes.Domain.LerayHopf
#print axioms NavierStokes.boundaryTracking
#print axioms NavierStokes.boundaryDensity
#print axioms NavierStokes.Review.hBySobolev
#print axioms NavierStokes.Review.fullWallStrict
#print axioms NavierStokes.Review.normalStrict
#print axioms NavierStokes.Review.exactTerminal
#print axioms NavierStokes.Review.testPressure
#print NavierStokes.Review.FreeTests
#print NavierStokes.Review.EnergyAE
#print axioms NavierStokes.Review.energy_of_ae
#print axioms NavierStokes.Review.free_iff_tests
#print axioms NavierStokes.Review.boundaryNonzeroTrace
#print axioms NavierStokes.Examples.radial_stop
#print axioms NavierStokes.Examples.radial_tracking
#print axioms NavierStokes.Examples.radial_density
#print axioms NavierStokes.Examples.smooth_flux
#print axioms NavierStokes.Examples.hemisphere_tracking
#print axioms NavierStokes.Examples.vortex_mem
#print axioms NavierStokes.Examples.vortex_ne
#print axioms NavierStokes.Examples.vortex_density
#print axioms NavierStokes.Review.minimum_extension
#print axioms NavierStokes.Review.timeTraceHalf_iff
#print axioms NavierStokes.Review.hByNormal
#print axioms NavierStokes.Review.normalDual_classical
#print axioms NavierStokes.Examples.wallStrictOn
#print axioms NavierStokes.Examples.normalStrictOn
#print axioms NavierStokes.Examples.strict_closure
#print axioms NavierStokes.Examples.any_patch
