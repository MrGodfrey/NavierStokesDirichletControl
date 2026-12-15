# Two time scales for normal boundary control

The proofs of [Theorem 1.1](../NavierStokes/Theorems/BoundaryTracking.lean) and [Theorem 1.2](../NavierStokes/Theorems/BoundaryDensity.lean) use the purely normal case of Sections 14–16. The paper also discusses oblique control and controlled reference trajectories. Here the tangential parameter vanishes and the prescribed reference is a free solution. General boundary data still range over all of $L^2_\gamma$.

## Common spatial support

Choose a point in the prescribed relatively open subpatch $\Gamma_0$. A local smooth defining function and normal tubular coordinates yield a smooth compactly supported cutoff $\chi$ equal to one near this point, with wall support compactly contained in $\Gamma_0$. Fix this cutoff before choosing derivative orders, iteration intervals or small parameters. On the smaller patch $S_1$, the relative interior of the set where $\chi=1$, a body force in an enlarged domain generates a smooth trajectory with vector boundary data. Its conversion to normal control keeps the same spatial support. See `BoundaryDirection/Patch`, `Window` and `BoundaryEntry/Transfer`.

Use the fast phase $\theta=t/\delta^2$ with layer thickness $\delta$. `NormalWave` and `BoundaryDirection/Synthesis` use zero-flux Neumann data and finitely many odd frequencies to synthesize a prescribed mean tangential velocity. Both real components of each complex mode are retained. For a vector trace $G$ with tangential projection $G_\tau$, the synthesized mean is $G_\tau+e$. First lift the error $e$ into the slow motion, then add the fast field $E$. In terms of the outward normal $n$, the wall identities are

$$
 U=G+e,\qquad E=-\delta^{-1/2}\beta n-(G_\tau+e),\qquad
 U+E=(G\cdot n-\delta^{-1/2}\beta)n.
$$

Here $\beta$ is the oscillatory sum of zero-mean drives. The minus sign converts the inward normal of the paper's fast modes to the outward normal of the control. In ambient space multiply $G\cdot n$ by a space-time cutoff equal to one wherever the wall data are nonzero. This gives a smooth compactly supported real function. See `Blocks.wall` in `BoundaryDirection/Field` and `Family.trace` in `NormalTrace`.

## Residuals and slow time

Along the normal coordinate, pair half-line problems of degrees one, two and three with solenoidal lifts and exterior harmonic corrections. Absorb self-advection of the outer potential flow into pressure. Project the mixed exterior force and cancel it with a primitive in the fast phase. Estimate quadratic and cubic interactions in the inner layer together with normal transport of that layer by the exterior field. See `NormalOuter/LineResidual`, `BoundaryDirection/WaveBound`, `WaveSplit` and `WaveBounds`.

Write $d_\partial$ for distance to the wall and $B$ for the uniform finite-order bound on the drives. The difference in the full Navier–Stokes operator on adding $E$, including the pressure increment, splits for all slow times as

$$
 R_1(t/\delta^2,t,\cdot)+R_2(t,\cdot).
$$

At fixed phase the $L^2$ norms of the slow derivatives of $R_1$ of orders zero through $k$ are at most $CB$. Shifting the phase by $\pi$ reverses the sign of $R_1$. At the physical phase,

$$
 \|d_\partial R_1\|_2\le CB\delta,\qquad
 \|R_2\|_2\le CB^2/\sqrt\delta,\qquad
 \|d_\partial R_2\|_2\le CB^2\sqrt\delta.
$$

These estimates use volume integrals of exterior bounds and exponentially decaying wall terms. Constants may depend on the fixed background, derivative order and modes. The fast field and both residuals vanish outside the oscillation window. See `WaveEstimate`. A slow linear solution may persist outside a shrinking window. Only the fast contribution to momentum then vanishes.

## Reaching a neighborhood in a fixed interval

Perform the replacement only within the smooth interval supplied by the enlarged domain. Leave a small margin at both ends for a strong correction on a slightly longer interval after lifting the small error. First make the error small, then fix the actual slow solution and all its constants. In `Blocks.build_fixed` absorb powers of the fixed drive bound into the constants before sending $\delta$ to zero.

[FixedForce](../NavierStokes/BoundaryDirection/FixedForce.lean) gives $\|R\|_2\le C/\sqrt\delta$ and $\|d_\partial R\|_2\le C\sqrt\delta$. Combined with a primitive for the exterior fast strain and an inner gradient estimate, these let [FixedWave](../NavierStokes/BoundaryDirection/FixedWave.lean) use $\sqrt\delta$ as the small parameter of the uniform [remainder estimate](Remainder.md). The ordinary residual need not decay in $L^2$. On the final interval without oscillations, the velocity and spatial derivatives of the approximation reduce to those of the slow solution. The terminal slow error and strong remainder each receive half the tolerance and both have zero trace. The normal control in `Patch.margin_transfer` uses only a vector trajectory with the required margin. The enlargement and entry time provide this margin without imposing a smooth extension of every free solution beyond its interval.

## Superlinear improvement on shrinking intervals

Let $0<h\le1$ be the length and $0<r<1$ bound the initial $V$ error. For each order $m$ of control derivatives choose

$$
 k=16(m+2),\qquad\alpha=1/k.
$$

The quantitative oscillation construction and smooth linear control determine a common finite loss $N\ge1$. Put

$$
 p=\frac{\alpha}{32(N+1)},\qquad \delta=r^\alpha,\qquad
 \sigma=ch r^{2p},\qquad B=e^{Wh^{-4}}\sqrt r\,\sigma^{-N},
$$

where $0<c\le1/12$ includes the safety margin. Choosing $N$ before $p$ avoids dependence of the amplitude bound on higher-order parameters still to be chosen.

[TrialCorrection](../NavierStokes/BoundaryDirection/TrialCorrection.lean) makes a strong correction to the momentum equation. The terminal error must be smaller than the bound on the whole interval. Pair $R_1$ with the adjoint velocity and shift the phase by $\xi$, setting

$$
 I(\xi)=\int F(t,t/\delta^2+\xi)\,dt.
$$

The time support is strictly inside the integration interval, hence $I'(\xi)=-\delta^2\int\partial_tF(t,t/\delta^2+\xi)\,dt$ with the slow derivative $\partial_t$. Since $I(\xi+\pi)=-I(\xi)$, we have $|I(\xi)|\le(\pi/2)\sup|I'|$. Repeating this $k$ times gives $\delta^{2k}$. [TestingOdd](../NavierStokes/BoundaryDirection/TestingOdd.lean), `TestingPath` and `TestingAdjoint` use antiperiodicity directly and avoid estimating primitive constants mode by mode.

Estimate the remaining nonlinear tensors and $R_2$ by duality. Once the fast field and control vanish, apply strong-solution smoothing on the free final interval. `TestingNormal` bounds both the control and the strong norm by $CB\delta^{-(2m+5/2)}$ and gives the terminal estimate

$$
 Ch^{-q}\big(e^{Wh^{-4}}r\sqrt\sigma+B\delta^{2k}+B^2\sqrt\delta\big),
$$

with fixed factors absorbed into constants. [ChoiceCost](../NavierStokes/BoundaryDirection/ChoiceCost.lean) ensures smallness for the strong correction, bounds control and strong norms by $e^{Xh^{-4}}r^{1/8}$ and bounds terminal error by $e^{Xh^{-4}}r^{1+p}$. Here $X$ may depend on $m$ and the fixed reference window. The step applies whenever $e^{Xh^{-4}}r^{1/8}\le1$.

## Recovering the original quantifiers

Select a smooth window of positive length within $(0,\tau)$ on the given free trajectory. Reach a small neighborhood by fixed-time normal approximation, then repeat the quantitative step on a countable schedule. The common spatial cutoff and estimates at successive orders make the sum smooth and compactly supported in ambient space. Strong convergence joins it to the reference trajectory at the accumulation time. Recover pressure on the entire cylinder after concatenation and follow the prescribed continuation at every time. General admissible data first reach $V$. Data in $H$ permit an initial free interval with zero boundary value, preserving smooth controls on any prescribed subpatch. See [ChoiceGain](../NavierStokes/BoundaryDirection/ChoiceGain.lean) and [PreparedProblems](PreparedProblems.md).

Theorem 1.2 combines tracking with a single-interval estimate for switching to a prescribed normal trace. The terminal error lies in $V$, so the velocity difference has zero trace. No value of a time $L^2$ class is prescribed at the isolated terminal time. See [SingleInterval](SingleInterval.md) and the [independent review](review/BoundaryImplication.md).
