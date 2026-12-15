# Strong evolution and control costs

Sections 9.1 and 11.1 distinguish spatial regularity from regularity in time.

## Linear evolution

Given a compact injection $i:V\to H$ of Hilbert spaces, $x\in V$ and square-integrable mass-space forcing $f$, `Stokes.solve` constructs a pair $(w,d)$. The path $w$ is continuous in $V$ on the closed interval, $iw(t)=ix+\int_a^t d$ at every time and $d$ is square integrable. On a common set of full measure in time, every $z\in V$ satisfies

$$
 (z,w)_V+(iz,d)_H=(iz,f)_H.
$$

Here $V$ is the zero-trace solenoidal graph space with the full $H^1$ inner product and $i$ extracts the velocity. The elliptic term includes the identity, which must be moved to the right in the physical equation. Existence and uniqueness hold even when the range of $i$ is not dense in $H$. The construction first projects the forcing onto the closure of the range.

At every time $t$, `Stokes.StrongSolution.maximal` gives

$$
 \|w(t)\|_V^2+\int_a^t\big(\|d\|_H^2+\|d-f\|_H^2\big)
 = \|x\|_V^2+\int_a^t\|f\|_H^2.
$$

First test the truncated equations by the time derivative. All truncation levels allow every $V$ test, so differences can be estimated directly. Strong convergence yields the solution. Truncating an arbitrary strong solution then recovers the identity. Difference quotients of $iw$ put $d$ in the closure of the range of $i$, allowing removal of the projection in the test and giving the formula with the original forcing. The spatial $H^2$ bound for velocity requires a separate argument.

For the free problem, `Energy/Uniqueness.lean` proves weak–strong uniqueness against an original Leray–Hopf solution using continuity in $V$ on the closed interval and square integrability of the mass derivative. The result requires neither global strong existence nor uniqueness of all weak solutions in dimension three.

## Further steps

1. The variational Stokes inverse for a load $g$ is `i.adjoint g`. The zero-trace characterization by compact support approximation and weak Neumann $H^2$ regularity accompany pressure recovery in $L^2$ by a right inverse of divergence. Differentiate the coupled velocity-pressure equation under wall-preserving deformations to obtain tangential derivatives. Recover normal derivatives from the equation and divergence constraint.
2. `Strong.linearFlow` maps initial data and forcing to the continuous state and square-integrable time derivative. Represent convection using the elliptic inverse of $f-d$. Higher-order compact spatial embeddings give a short-time contraction. Time rescaling and elliptic regularity yield a smooth reference interval.
3. Exponential time weights give contractions on the full interval for the forward and adjoint drifts with smooth coefficients. A product formula for the pairing and extension by duality turn local observation into internal control. See `Observability/RemoveWeights.lean` for the cost after removing the Carleman weights and [the observability review](review/Observation.md) for the weighted estimate and control.
4. For the effect of mollifying the body force on the terminal $L^2$ state in Section 11.1, translation estimates using the adjoint's $L^2$ time derivative and first spatial derivatives on an early window offer an alternative to a $C^1$ estimate. Boundary control may require separate higher-order estimates.

## Potential flow

`Potential/Second.lean` and `Potential/Regularity.lean` give second weak derivatives for the normalized Neumann inverse with $L^2$ data and smooth representatives up to the boundary for smooth data. Unique continuation of harmonic distributions on a punctured domain and local affine cutoffs yield `Domain.runge_point`. Gradients at any interior point are spanned by smooth compactly supported mean-zero sources in the control region. See `Potential/BoundaryRunge.lean` for higher-order tangential approximation and `Remainder/SlowFlow.lean` for the return motion and slow solution.
