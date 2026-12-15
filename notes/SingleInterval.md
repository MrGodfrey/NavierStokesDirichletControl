# A single energy estimate for terminal trace switching in Section 8

Compare `lem:switch` in manuscript lines 2010–2110. Solving once for the homogeneous correction $z$ avoids restarting between the ramp and hold and requires no exponential weight. Theorem 1.2 uses incoming states $v\in V$, so $\|P(v-y)\|_2=\|v-Py\|_2$. This identity may fail for the general $v\in V_\Gamma$ allowed in the paper.

## A prefix estimate from the lift

Put $b(t)=(1-\lambda(t/h))v+\lambda(t/h)y$ for a smooth nondecreasing $\lambda$ constant at zero and one near the respective endpoints. Hold $b=y$ until $h+s$. Write $u=b+z$ with $z(0)=0$ and zero boundary trace for $z$. Set $K=\|v\|_{H^1}+\|y\|_{H^1}$, $J=\|y\|_{H^1}$ and $d=\|v-Py\|_2$.

On the ramp $-Pb_t$ has $L^1_tL^2_x$ norm $d$. The remaining forcing has $V'$ norm at most $C'(K+K^2)$. On the hold take $T_y=\nabla y-y\otimes y$, so $\Delta y-(y\cdot\nabla)y=\operatorname{div}T_y$ with $(\nabla y)_{ij}=\partial_jy_i$ and $(\operatorname{div}T)_i=\sum_j\partial_jT_{ij}$. By $H^1\hookrightarrow L^4$, $T_y\in L^2$. Choose a smooth compactly supported tensor $S$ with $\|T_y-S\|_2\le\xi$ and set $F=\|\operatorname{div}S\|_2$. With gradient norm on $V$, the $V'$ norm of $\operatorname{div}(T_y-S)$ is at most $\xi$. Pair the regular part directly with $z$ in $L^2$, optionally applying the contractive Leray projection first.

Write $E(t)=\|z(t)\|_2^2$, $Q(t)=\int_0^t\|\nabla z\|_2^2$ and $M=\sup_{[0,h+s]}E$. Spend one quarter of the gradient dissipation each on the mixed term and the $V'$ forcing. Doubling the energy inequality gives on each prefix starting at zero

$$
 E(t)+Q(t)\le AM+B+2p\sqrt M,
$$

where

$$
 A=C_0[h(1+K^4)+s(1+J^4)],\qquad
 B=C[h(K+K^2)^2+s\xi^2],\qquad p=d+sF.
$$

The estimate must hold for the final solution. A Galerkin bound alone cannot justify replacing the right-hand supremum by the possibly smaller supremum of the limit. First pass the energy inequality with actual pairing integrals to the limit as in Step 2 of `lem:prep`, then estimate the limit. The single interval removes only the restart at $h$. Strong continuity at admissible terminal times still uses energy inequalities from almost every starting time.

## Absorption and timing

For $A\le1/4$, using $2p\sqrt M\le M/4+4p^2$ gives

$$
 E(t)+Q(t)\le M/2+B+4p^2.
$$

Take the supremum using $Q\ge0$ to obtain $M\le2B+8p^2$. Substitution yields $E(t)+Q(t)\le2B+8p^2$, with no need for the supremum to be attained. If $d\le\rho$ and $h(K+K^2)^2\le\rho^2$, then

$$
 \frac{Q(h+s)}s\le(2C+16)\left(\frac{\rho^2}s+\xi^2+sF^2\right).
$$

Given $\eta,L>0$ and a Poincaré constant $C_P>0$, take $\varepsilon=\eta^2/(4C_P^2)$. In `switch_parameters` use the time budget

$$
 L'=\min\{L,[4(1+C_0(1+J^4))]^{-1}\}
$$

and coefficients $1+4C_0$ and $2C+16$. Choose $\xi$, then $S$ and its associated $F$, followed by $s<L'/2$ and $\rho>0$. Only once $v$ is known use $K$ to select $h<L'/2$. The two intervals each contribute at most $1/8$ to $A$. The mean bound is strictly below $\varepsilon$, and the projection radius is independent of $K$.

In hold coordinates put $Y(t)=\|\nabla z(h+t)\|_2^2$. If $Y\ge m\ge0$ at every good time in the second half, then $Q(h+s)\ge sm/2$. By `good_time` there is $s/2<t<s$ with $C_P^2Y(t)<\eta^2$. Here $b=y$ and $z(h+t)\in V$. Poincaré's estimate gives $\|u(h+t)-y\|_{H^1}<\eta$ with exact trace in total time $h+t<L$.

## Verification

In `NavierStokes/Control/SingleInterval.lean` the results `single_interval_parameters`, `prefix_energy_bound`, `single_interval_mean` and `traceSwitch_of_single_interval` were checked with `lake env lean NavierStokes/Control/SingleInterval.lean`. The axiom checks list only `propext`, `Classical.choice` and `Quot.sound`.

`SmoothResidualApprox`, `PrefixEnergy`, `GoodTimeLowerBound` and `SingleIntervalSolutions` separate the scalar hypotheses from the physical construction in `Control/RampEnergy`, `RampEquation` and `RampSolution`. Terminal error lies in $V$ and the full $H^1$ norm controls $L^2$ error. With strong continuity at both ends and normal traces recorded for the same path, `Domain.rampSolutions` gives the switching solution required to [deduce 1.2 from 1.1](../NavierStokes/Equations/BoundaryImplication.lean). See the [independent review](review/BoundaryImplication.md).
