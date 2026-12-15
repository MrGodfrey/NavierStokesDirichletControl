# From the manuscript to the Lean proofs

All four proofs start with short-time approximation using a vector force. The interior problem requires the removal of all but one force component. The boundary problem uses a larger domain, restricts a trajectory to the original domain and then replaces vector boundary data by normal data. Exact tracking in either problem needs a quantitative improvement on a shrinking sequence of intervals.

[Paper](../paper/main.pdf) · [Statements in Lean](../NavierStokes/Equations/Targets.lean) · [Review of the definitions](review/DefinitionAudit.md) · [Proof dependencies](ProofChecks.md)

## How to read the four arguments

**[Theorem 1.1](../NavierStokes/Theorems/BoundaryTracking.lean).** Normal boundary preparation brings general data to a zero-trace state. A fixed-time approximation reaches a neighborhood of the prescribed solution. Local control on successively shorter intervals then achieves equality. For initial data in $H$, the preparation can use zero control. The later smooth control has compact support in the chosen subpatch.

**[Theorem 1.2](../NavierStokes/Theorems/BoundaryDensity.lean).** Invoke 1.1, approach the Leray projection of the target, change the trace and adjust the time spent at rest. If the target belongs to $V_{\Gamma,\mathbf n}$, the construction retains that target and obtains the two strict error bounds and the exact trace at the same endpoint.

**[Theorem 1.3](../NavierStokes/Theorems/InteriorTracking.lean).** Use the scalar approximation to enter a small neighborhood on a regular interval of the given reference. Prove the improvement separately in dimensions two and three. A countable concatenation gives exact tracking. An orthogonal change of variables transfers the controls to the prescribed direction.

**[Theorem 1.4](../NavierStokes/Theorems/InteriorDensity.lean).** A free initial interval supplies a state in $V$. Apply the scalar approximation on the remaining interval. Targets outside $V$ follow from density in $H$.

The only use of one main theorem by another is 1.2 using 1.1. Both interior results use [the same approximation lemma](../NavierStokes/Theorems/InteriorEntry.lean#L77). There is also a separate [implication from 1.3 to 1.4](../NavierStokes/Equations/InteriorImplication.lean#L45). One may stop the initial motion, then follow a short free orbit from the target on the last interval. The final proof of 1.4 does not invoke this implication.

## Section map

The links identify parts of the proof used for the four statements. Individual intermediate estimates may differ in scope.

| Paper | Mathematical step | Lean modules and notes |
| --- | --- | --- |
| 1 | Geometry, data, control support and the equations | [Domain](../NavierStokes/Spaces/Domain.lean), [Trace](../NavierStokes/Spaces/Trace.lean), [Weak](../NavierStokes/Equations/Weak.lean), [Targets](../NavierStokes/Equations/Targets.lean) |
| 2 | Harmonic approximation and return flow | [BoundaryRunge](../NavierStokes/Potential/BoundaryRunge.lean), [Motion](../NavierStokes/Potential/Motion.lean) |
| 3 | Transport and the slow trajectory | [SlowFlow](../NavierStokes/Remainder/SlowFlow.lean) |
| 4–5 | Oscillating layers, mean slip and outer correction | [InnerConstruction](../NavierStokes/Layers/InnerConstruction.lean), [OuterConstruction](../NavierStokes/Layers/OuterConstruction.lean) |
| 6 | Modified energy and terminal estimates | [FastExistence](../NavierStokes/Remainder/FastExistence.lean), [Remainder](Remainder.md) |
| 7 | Vector approximation at a prescribed time | [FixedDrive](../NavierStokes/Control/FixedDrive.lean), [VectorSteering](../NavierStokes/Control/VectorSteering.lean), [Review](review/VectorControl.md) |
| 8 | Admissible data, preparation and terminal trace | [TangentDensity](../NavierStokes/Spaces/TangentDensity.lean), [Prepare](../NavierStokes/Control/Prepare.lean), [RampSolution](../NavierStokes/Control/RampSolution.lean) |
| 9 | Regular intervals and restart times | [RegularWindow](../NavierStokes/Strong/RegularWindow.lean), [Regularity](RegularWindow.md) |
| 10 | Planar line integrals and four modes | [OscPlanar](../NavierStokes/Stress/OscPlanar.lean), [Scalar approximation](ScalarDensity.md) |
| 11 | Observability, control cost, planar gain and iteration | [UniformSupport](../NavierStokes/Observability/UniformSupport.lean), [PlanarGap](../NavierStokes/Harmonic/PlanarGap.lean), [Schedule](../NavierStokes/Iteration/Schedule.lean) |
| 12 | Translation moments, torque and compact stress | [RotationSolution](../NavierStokes/Stress/RotationSolution.lean), [Stress review](review/CompactStress.md) |
| 13 | Two scales and spatial endpoint gain | [SpatialGap](../NavierStokes/Harmonic/SpatialGap.lean), [Endpoint](../NavierStokes/Three/Endpoint.lean), [Response bounds](Harmonic.md) |
| 14 | Vector control on the enlarged domain | [Entry](../NavierStokes/BoundaryEntry/Entry.lean), [Transfer](../NavierStokes/BoundaryEntry/Transfer.lean) |
| 15 | Normal oscillations and tangential cancellation | [WaveBounds](../NavierStokes/BoundaryDirection/WaveBounds.lean), [NormalEntry](../NavierStokes/BoundaryDirection/NormalEntry.lean) |
| 16 | Normal gain, closed-interval tracking and trace prescription | [WaveStep](../NavierStokes/BoundaryDirection/WaveStep.lean), [ChoiceGain](../NavierStokes/BoundaryDirection/ChoiceGain.lean), [BoundaryImplication](../NavierStokes/Equations/BoundaryImplication.lean) |

## Analytic inputs

The development proves [Leray–Hopf existence](../NavierStokes/Equations/Existence.lean), [pressure recovery from solenoidal tests](../NavierStokes/Pressure/Recovery.lean) and [pressure across joins](../NavierStokes/Pressure/Evolution.lean). Each result gives a trajectory with one scalar distributional pressure on the entire open space-time cylinder.

- **Section 3.** The analytic inputs associated with Temam in the paper use the [physical Hilbert spaces](../NavierStokes/Energy/PhysicalStage.lean), [Galerkin basis](../NavierStokes/Energy/GalerkinBasis.lean), [second-order](../NavierStokes/Stokes/TransportRegularity.lean) and [higher-order](../NavierStokes/Stokes/FiniteRegularity.lean) Stokes estimates, the [relative convection bound](../NavierStokes/Strong/Convection.lean) and [local existence](../NavierStokes/Strong/Local.lean).
- **Sections 7 and 9.** For a given free solution, [local weak–strong uniqueness](../NavierStokes/Energy/Uniqueness.lean) and regularity provide a smooth subinterval. The four targets do not require the generalization to controlled references with prescribed divergence on a larger domain.
- **Section 11.** For smooth backgrounds, the proof establishes the [weighted heat estimate](../NavierStokes/Observability/HeatConjugate.lean), [adjoint Carleman estimate](../NavierStokes/Observability/AdjointCarleman.lean), [observability with localized support](../NavierStokes/Observability/UniformSupport.lean), [dual control](../NavierStokes/Linear/Control.lean) and [regularization](../NavierStokes/Linear/SmoothingControl.lean). Both tracking theorems use these estimates. Theorem 1.2 inherits them through 1.1.

## Changes to the argument

**Section 6.** Orthogonal projection onto a scaled graph constructs a self-adjoint smoother with an approximation bound and admissible test fields. Modified energy absorbs the rapidly oscillating strain. Choose the strong-norm threshold first, then the constants in the relative bound, and finally the small scale. A weighted integral on the interval preceding a hypothetical first contact rules it out. See [the full argument](Remainder.md), [graph smoothing](GraphSmoothing.md) and [integrated estimates](IntegratedBarrier.md).

**Section 7.** Fix a short final motion from rest that comes within $\eta/2$ of the target. Initial-data stability supplies a radius for joining that motion with less than $\eta/2$ additional error. Apply stability again to the zero solution over the full available duration. Only now choose the first short control to reach the resulting smaller ball and use free evolution for the unused time. This [argument](../NavierStokes/Control/ShortTime.lean#L49) avoids an intermediate exact stop in Lemma 7.2(ii). Tracking still needs the linear estimates of Section 11.

**Section 8.** A [single correction](SingleInterval.md) covers the ramp and hold. Fix the holding duration and projection tolerance before shortening the ramp to suit the incoming state. The proof needs only $v\in V$, so $\|P(v-y)\|_2=\|v-Py\|_2$. The general switching lemma in the manuscript allows $v\in V_\Gamma$ and retains $P(v-y)$.

**Sections 10–13.** Planar modes use a real Hilbert-space resolvent estimate. The three-dimensional argument distinguishes the presence of tangential rigid rotations and retains both signs of torque. Integer wave vectors and polynomial amplitudes produce a compact stress with an isotropic correction absorbed by pressure. The quantitative argument needs uniform bounds on finitely many derivatives and the first harmonic correction of the exterior modes. The [compact-mode estimate](../NavierStokes/Harmonic/Compact.lean#L88) uses an error of order $B\delta^2$, sufficient for the combined $\delta^{3/2}$ bound. The [paper](../paper/main.tex#L3606-L3613) gives a finer power for this intermediate estimate.

**Sections 14–16.** Opposite directions and distinct odd frequencies combine signed tangential components through $((1+c)^2-(1-c)^2)/4=c$. On shrinking time intervals the proof controls residuals, high derivatives and endpoint improvement together. A phase shift by $\pi$ reverses the sign of the oscillatory pairing, permitting repeated integration by parts. See [normal control](Normal.md) and the [boundary review](review/Theorems11and12.md).

## Scope of the conclusions

The [reference test](FreeReference.md) checks the equivalent solenoidal formulation. Once the controlled solution reaches the reference, it follows that same trajectory, even beyond a possible loss of regularity. The [terminal trace](BoundarySpaces.md) belongs to the terminal velocity, without choosing an isolated point value of a time-integrable control. [Iteration](review/Iteration.md) requires fixed compact spatial support, convergence of each derivative at the accumulation time, summability of dissipation and a global weak equation.

The four main statements do not include oblique control, tracking a controlled reference or the extra strong-solution intervals mentioned in the remarks.
