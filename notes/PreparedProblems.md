# Preparing rough data and constructing the controls

## Logical dependencies

`Targets.BoundaryTracking.density` gives Theorem 1.2 from 1.1. Independently, `Targets.InteriorTracking.density` gives 1.4 from 1.3. Both take the duration and tolerance as given. The boundary proof chooses the holding time before obtaining the incoming state, then sets the trace ramp duration using that state. The interior proof tests against the fixed initial velocity to find an early $H^1$ recovery time on any free Leray–Hopf solution. See the reviews of [boundary density](review/BoundaryImplication.md), [drift estimates](review/DriftEstimate.md) and [interior density](review/InteriorImplication.md).

Both equivalences in `Equations/TrackingEquivalence.lean` are independent of any controllability assumption.

1. `Spaces/TangentDensity.lean` eliminates the tangential component by smooth variable-radius averaging and an antisymmetric tensor lift. This proves density of the normal-trace subspace in the admissible initial space.
2. `Control/MixedExistence.lean` uses a skew-symmetric convection form for the mixed problem to obtain a weakly continuous velocity, pressure and scalar boundary control. Smooth solenoidal tests have zero trace, so the skew form agrees with convection in the target equation. Stop at a time of strong continuity with state in the normal-trace graph.
3. `Control/Prepare.lean` reduces the trace linearly to zero on the next interval, replacing the smooth ramp in the paper. The lift derivative is square integrable in time, and integration by parts creates no jump at the transition. After reaching zero trace wait until the next time of strong continuity and membership in $V$. Each interval takes less than half the available time.
4. Choose a common admissible restart time for the free segment and prescribed reference. With $H$ data the prefix uses zero control, keeping the smooth control compactly supported inside the allowed open time interval and specified subpatch. General data may use nonsmooth controls in the two preparation stages. Time translation gives the converse implications with pointwise agreement on the closed tail.

## Realizing the reductions

In `Iteration/Regular`, `Domain.ScalarGain.prepared` and `Domain.NormalGain.prepared` require two constructions. First reach the reference state at the start of a regular interval with sufficiently small error in $V$. Then obtain a quantitative single-step improvement with controlled support for this regular reference.

- The normal boundary case uses `Patch.margin_transfer`, `MarginTransfer.normal_entry` and `Patch.wave_supply`. See [Two time scales](Normal.md).
- For the interior problem, `horizontal_entry` and `vertical_interior` approximate along coordinate axes. `Harmonic.planar_gap` and `Harmonic.spatial_gap` provide the quantitative bounds before transformation back to the prescribed direction. See [Scalar approximation](ScalarDensity.md) and [Strong estimates](Harmonic.md).
- A [regular interval](RegularWindow.md) is selected directly from the prescribed trajectory. The solution follows its specific continuation on the closed tail. The final theorems supply all these constructions.

Although both tracking results imply density, only 1.2 invokes another main theorem, namely 1.1. The direct proof of 1.4 shares the neighborhood construction with 1.3 and requires no iteration.
