# Theorem 1.3 — exact tracking by a scalar interior control

The review of `a9ef8c7c29313ab25586cdfe44bfc3e2c27151a2` compared [the statement](../../paper/main.tex#L226-L253) and lines 107–110 and 146–149 with [interiorTracking](../../NavierStokes/Theorems/InteriorTracking.lean). The closed theorem supplies its own three-dimensional response estimate through `Three.tracking Harmonic.spatial_gap`.

## Meaning of the statement

[Targets](../../NavierStokes/Equations/Targets.lean#L77-L84) quantifies over dimensions two and three, smooth bounded connected domains, each prescribed unit vector $e$, then every nonempty open $\omega\subseteq D$. For $0<\tau<T$, arbitrary $x\in H$ and any prescribed free Leray–Hopf trajectory $v$, there is a real smooth $\zeta$ with compact support inside $(0,\tau)\times\omega$. The force is $\zeta e$ everywhere. The controlled solution equals $v$ as an $L^2$ state for each $t\in[\tau,T]$, including both endpoints.

Ambient gradient tests in `Spaces/Trace` encode divergence-free extension by zero, retaining circulation in multiply connected domains. The form space adds the zero-trace condition in the full Sobolev graph norm. [Weak](../../NavierStokes/Equations/Weak.lean#L55-L112) includes one distributional pressure, integrability of both integrals, weak continuity, strong attainment of initial data, actual square-integrable weak gradients and the energy inequality from the initial time and almost every subsequent starting time.

## Proof dependencies

- `Equations/Rotation` reflects the prescribed axis, domain, data and control region together. Pullback restores the force and its topological support.
- `Free.common_start` selects an admissible restart before $\tau$. `Strong.regular_window` uses local weak–strong uniqueness on the prescribed path. `Domain.scalar_entry` approximates the state at the chosen regular time.
- `Domain.planarAxis` and `Three.three_prepared` fix compact spatial supports inside the control region. `Harmonic.planar_gap` and `Harmonic.spatial_gap` supply the estimates, retaining the first exterior correction. `Three/Step` validates the scale and propagation hypotheses. The proof uses `Observability.Heat.uniform_support` and `Domain.ShortDrive.prescribed`.
- `Iteration/Window` chooses the admissible radius before approximation. `Iteration/Smooth` sums controls with summable derivative bounds of each fixed order. `Iteration/Follow` and `Pieces` recover the velocity at the accumulation time by uniform error decay. `Pressure/Evolution` recovers the pressure across joins. `Restart` and `leray_tail` attach the same free continuation without assuming global uniqueness.

## Evidence

The review traced 1,192 imported project modules and 11,071 reachable project theorem bodies. It found no project axioms, unsafe or opaque dependencies. Only `propext`, `Classical.choice` and `Quot.sound` appeared. This check used existing objects. The subsequent [unit ball example](../../NavierStokes/Examples/Interior.lean#L110-L145) tracks a nonzero free swirl from rest. Strong initial continuity keeps the swirl nonzero at some positive $\tau$. The energy inequality then forces the control to be nonzero.

```lean
import NavierStokes.Examples.Interior
open NavierStokes NavierStokes.Examples
#check strict_test (i := (0:Fin 2)) (j:=1) (by decide) (.inl rfl)
#check strict_test (i := (0:Fin 3)) (j:=1) (by decide) (.inr rfl)
#print axioms swirl_data
#print axioms literal
#print axioms strict_test
#print axioms NavierStokes.interiorTracking
```
