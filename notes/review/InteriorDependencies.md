# Dependencies of Theorems 1.3 and 1.4

The review at `a9ef8c7c29313ab25586cdfe44bfc3e2c27151a2` compared [the paper](../../paper/main.tex), lines 224–267, with [Targets](../../NavierStokes/Equations/Targets.lean), [Weak](../../NavierStokes/Equations/Weak.lean), the spaces and both proofs. It checked how Sections 7 and 11.1 enter the results. No additional hypothesis, lost quantifier or circular dependency was found in these steps.

In dimensions two and three the domain, any unit direction $e$ and any nonempty open $\omega$ inside the domain are fixed before constructing the real control. Its zero extension is smooth and compactly supported in the required open cylinder. The solution retains the initial value strongly, weak continuity, $H$ membership at every time, integrability, distributional momentum with pressure and the energy inequalities from the initial time and almost every later starting time.

- [Theorem 1.3](../../NavierStokes/Theorems/InteriorTracking.lean) reaches the given free trajectory at every time of $[\tau,T]$. Control stops before $\tau$. The proof uses `Targets.interiorTracking_of_axes`, `planar_prepared` and `three_prepared`. Both dimensions use `Linear.smooth_interior` through `Linear/SmoothingDeliver` and `Three/Step`, respectively.
- [Theorem 1.4](../../NavierStokes/Theorems/InteriorDensity.lean) uses `Domain.scalar_reach_near`. Select an intermediate $V$ value on a free solution, apply `Domain.scalar_entry` and concatenate with the initial unforced path. `Control.extend_target` treats a target already in $V$ directly. Other $H$ targets follow by density. The same solution meets the strict $L^2$ and applicable full $H^1$ bounds. Its proof bypasses observability, `Linear.null_control` and Theorem 1.3.

## Linear control for tracking

In Section 11.1 (lines 2546–2687), `Linear/Drifts` and `Linear/Adjoint` pair the negative symmetric tensor divergence with a symmetric gradient contraction. Both mass terms compensate for the zeroth-order graph term. `Background.dual` reverses time on the fixed reference window.

`Observability/AdjointCarleman.slab_estimate` constructs the observation region inside the prescribed open set and fixes the weights, thresholds and constants before choosing the duration and solution. The shifted pressure is $\pi-B\cdot u$. Its derivative includes both product terms. `Slab.local_control` localizes the pressure gradient. `Heat.estimate` absorbs the high-order remainder using $1/(2(C+1))$ and the larger of the two thresholds.

The middle third of the interval yields the terminal estimate with cost $\exp(C/\ell^4)$. The proof uses `uniform_support` from `UniformSupport`. Adjoint terminal data in the $V$ graph suffice because `Linear/Control.null_control` tests against the forward terminal value $w(b)\in V$. Its squared mass vanishes and injectivity gives $w(b)=0$. This argument does not establish every $H$-terminal-data variant of the observation inequality.

The active window starts at $a+h/3$ and lasts $h/6$. The unsmoothed control vanishes throughout $[a+h/2,a+h]$. Smoothing at scale $\sigma^2$ keeps the support in $[a+h/4,a+3h/5]$ times a fixed compact subset of the control region. The terminal $L^2$ error is at most $R\sigma$ and derivatives of order $j$ cost at most $C_j\sigma^{-2(d+1+j)}R$. The dependencies include `adjoint_time_bound` and `adjoint_gradient`.

## Prescribing the duration

Both proofs use `Domain.layerDrives`, `ShortDrive.prescribed`, `ShortDrive.vector_arc` and `VectorArc.classical_from`. The separately stated `Domain.vector_steering` is a corollary. For comparison with lines 1622–1650 and 1751–1838, [ShortTime](../../NavierStokes/Control/ShortTime.lean) first chooses a motion from rest of duration $s<T$ ending within $\varepsilon/2$ of the target. Stability of this fixed motion sets the input radius. Stability at zero over the whole duration $T$ then sets the waiting radius. Only now is a motion of duration $r<T-s$ chosen to approach rest. Free evolution fills $T-s-r>0$, and the two strict half-errors add to less than $\varepsilon$.

`StrongDependence` obtains stability by finitely many local intervals along an existing strong solution. No global strong existence for arbitrary three-dimensional data or preliminary exact null control is required. `VectorArc` supplies an early free interval and a short free extension at the end. This gives smooth representatives through the requested final time. `Theorems/InteriorEntry` rotates back while preserving the full norm, support, equation and initial condition.

## Evidence

Traversal of existing proof bodies, including private constants, gave the following counts. The roots and `terminal_observation`, `uniform_support`, `ShortDrive.prescribed` and `vector_steering` used only `propext`, `Classical.choice` and `Quot.sound`. The layer constructions, response estimates and full clean build were outside this particular check.

| Root | Project constants | Theorem bodies |
|---|---:|---:|
| `NavierStokes.interiorTracking` | 13401 | 11071 |
| `NavierStokes.interiorDensity` | 9963 | 8240 |
