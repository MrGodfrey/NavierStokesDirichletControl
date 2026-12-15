# Quantitative strong-solution estimates in Sections 11 and 13

The two-dimensional conclusion `planarTracking` in `Theorems/PlanarTracking` gives pointwise agreement with the prescribed free trajectory on the closed tail for every unit direction, open control set and tracking time. The reference can be any weak solution satisfying the definition.

## Four oscillatory modes

`Harmonic/Resolvent` and `Bounds` use orthogonal projection in a real Hilbert space. Let $i$ embed $V$ into $L^2$ and let $i^*$ be its adjoint. Projecting $(A,0)$ onto the graph of $\nu ii^*$ gives $q+\nu ii^*z=A$ and $z=\nu ii^*q$. Under $1\le\delta^2\nu\le4$, the estimate

$$
 \langle q,A\rangle\le K(\|q\|+\delta^{-1}\|i^*q\|)
$$

controls both components and their $V$-valued responses. For tangential profiles, `StaticCut`, `StaticPressure` and `Static` combine an exponential wall cutoff with second-order Dirichlet Stokes regularity to get $K\le CB\sqrt\delta$. The layer costs $\sqrt\delta$ in $L^2$ and the cutoff derivative costs $1/\sqrt\delta$. Tangency removes the pressure pairing. This provides the planar accuracy in Section 11 without constructing parameter-dependent physical boundary layers for each wave.

## Time primitives

For the linear equation with smooth drift, let $p$ be a small approximate primitive of $f$. It suffices that $\delta\|f\|$, $\delta\|p'\|$, $\delta^{-1}\|p\|$ and $\|f-p'\|_{V'}$ share a bound $K$. `Harmonic/Estimate` estimates the energy $\|iw-p\|^2+\delta^2\|w\|^2+K^2$ to bound the $L^2$ error over the entire interval. `Tone` and `Single` construct $p$ for each sine and cosine, accounting for amplitude derivatives, the heat operator and background drift. `Comparison` and `PlanarControl` separate the four modes and the slow correction force, retaining arbitrary small initial data in $V$.

## Exact tracking

`Nonlinear` and `PlanarGap` apply the whole-interval bound to a strong perturbation solution and absorb the quadratic error. Free evolution after the waves and forcing stop yields a final $V$ bound. `Linear/SmoothingPrepared` applies the resulting `StrongGap` to the single-step estimate and countable concatenation before the accumulation time. `Domain.scalar_entry` first reaches an arbitrarily small neighborhood on a regular reference interval. A change of coordinates and preparation of rough data give `planarTracking`.

## Three dimensions

`Theorems/InteriorTracking.lean` proves `interiorTracking : Targets.InteriorTracking`. The reduction in `Three/Tracking` requires `Three.GapLaw` on every open control region, proved independently in `Harmonic/SpatialGap`.

- `Three/ExteriorData` simultaneously constructs complex exterior modes to balance torque and 162 real compact modes to eliminate the remaining stress, with uniform finite-order bounds and remainders. `Three/Dilate`, `Restore` and `Physical` transfer estimates from a fixed box to short windows.
- Compact modes have spatial velocity in the zero-trace graph space, so the $V$ norm controls static work directly. `Harmonic/Compact` uses length $\delta^4/\sqrt l$ at each frequency $l$, giving linear response error of order $B\delta^2$.
- Exterior modes require the $O(\delta)$ harmonic correction. Construct a complex response for each real component of each complex mode, separating the original profile and slow amplitude. Apply the spatial Helmholtz decomposition to the mixed background and leading oscillation, then take the negative primitive in fast phase. `Three/ExteriorLayerCancel`, `Harmonic/ExteriorHeat` and `ExteriorIdentity` verify the cancellation signs and pressure. The physical layer enforces zero boundary values and divergence.
- Subtract the leading term from the mixed harmonic correction. First-order remainder estimates in `Layers/ComplexResponse` give $O(\delta^2)$ bounds on the remaining function and first spatial derivatives. `RepairTone` handles the fast leading term's time primitive. `Remainder/LayerNorm` and the Hardy estimate bound the wall contribution, yielding $B\delta\sqrt\delta$ accuracy in $L^2$ over the whole interval. `ExteriorSum` and `ExteriorClose` retain spatial representatives of the leading harmonic term and the wall layer for duality.
- Apply strong estimates on the free interval after oscillations stop. `Three/Endpoint` controls the physical velocity error, boundary-layer stress tests and adjoint integrals at distinct frequencies. `Three/Budget`, `Step` and `Prepared` feed the terminal improvement into the iteration. Initial data need only lie in $H$ and the reference trajectory is arbitrary. The same orthogonal transfer and preparation of rough data apply in both dimensions.

All order bounds above have constants independent of the small scale and slow amplitudes. Lean states them with existential constants and individual inequalities.
