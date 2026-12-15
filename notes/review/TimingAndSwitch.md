# Prescribed time, integrated energy and trace switching

At `01c5991b9ea976c421845e81e3de4abc110a33b8` the four modules below proved conditional timing and scalar estimates. This review checked existing objects against the estimates in the [paper](../../paper/main.tex). All 11 theorems and five definitions used only `propext`, `Classical.choice` and `Quot.sound`. Physical realizations were separate obligations. The later [boundary review](Theorems11and12.md) records the final implementation.

| Module | Git blob prefix | Theorems | Definitions |
| --- | --- | ---: | ---: |
| Control/ShortTime | `5358e46c` | 3 | 4 |
| Control/BoundaryTiming | `03348aaf` | 3 | 1 |
| Energy/BootstrapBarrier | `467304af` | 2 | 0 |
| Energy/BootstrapIntegrated | `1087dc10` | 3 | 0 |

## Timing arguments

For [lines 1757–1837](../../paper/main.tex#L1757-L1837), let $R(t,x,y)$ represent strong vector steering in $V$ with smooth force compactly supported in $(0,t)\times Q$. `Composes` joins matching endpoints after extending both controls by zero. `ShortApprox` provides arbitrarily short motions from a regular value to near zero and from rest to near the target. `StableFrom` perturbs the initial state of a fixed terminal motion in $V$. `CanWaitNear` follows by restricting a small free strong solution over the full time budget. First select the terminal motion of length $s<T$ and error below $\eta/2$, then the stability and waiting radii, then an initial arc of length $r<T-s$. Free evolution fills $T-s-r$. `prescribed_after_prefix` additionally permits a free prefix ending before any prescribed $\tau$. The energy inequality across the join must be verified.

For lines 4843–4867 use the $L^2$ metric and let $P$ project onto $\overline V^{L^2}$. Theorem 1.1 applied to rest yields `stop` with terminal strong continuity. Tracking a short local trajectory from a $V$ datum gives `localPath`. `short_from_rest` need only approximate $Py$ in $L^2$. Fix the switch radius before choosing $v\in V$ so that $P(v-y)=v-Py$. With approach and switch lengths $s,t<T/4$, drive to zero in $T/2$ and wait $T/2-s-t$ before both stages. `extend_target` preserves $u(T)-y\in V$ and strict $H^1$ error for normal $H^1$ targets, using closure only for the others.

## Integrated estimates

For lines 1551–1609, 1823–1833, 3442–3458 and 4547–4573 the hypotheses must hold on every subinterval of an existing solution or Galerkin approximation.

1. `below_barrier` excludes first contact using continuity and strict improvement on every prefix. `stability_by_increments` uses continuous $Y\ge0$, continuous increasing $P$ and increasing $F$ with $\Delta Y\le m\Delta P+\Delta F$ whenever $Y<K$ and $Y\le m$. Choose $N$ with $\Delta P\le N/2$, then require $2^N(Y(a)+\Delta F)<K$.
2. `modified_energy_integrated` uses $Q(t)=\int_a^t Y$ and corrected energy $E$, both continuous, nonnegative and initially zero. For $E\le m$ require $\Delta E+\Delta Q/2\le C(m+m^3+\rho)\Delta t$. Choose $2C(b-a)\le N/2$ and $2^NC(b-a)\rho<1$. This gives $E(t)+Q(t)/2\le2^NC(t-a)\rho$.
3. `uniform_h1_integrated` uses $Y(a)=0$, $\Delta Q\le B\rho$, $\Delta t\le\Delta Q$ above one and $\rho\Delta Y\le A(\Delta Q+\Delta t+\rho K^2\Delta Q)$ below $K$. Set $K>\max(1,1+3AB)$ before taking $0<\rho K^2\le1$. From the last crossing of one to first contact one would have $K-1\le3AB$. The three scales are $\delta^2,\varepsilon^2,\delta$.
4. `terminal_h1_integrated` uses averaging on a fixed final interval and $Y(b)-Y(u)\le D(1+K^2)(Q(b)-Q(u))$. Thus $Y(b)=O(\rho)$ and the form error is $O(\sqrt\rho)$.

## Proposed reductions for Section 8

For arbitrary relatively open patches, approximate the normal trace of $v\in V_\Gamma$ in $L^2$ by smooth interior patch data $h_j$ corrected to zero mean. For harmonic Neumann solutions $q_j$ with zero volume mean, Green's formula, trace and Poincaré give $\|\nabla(q_j-q_k)\|_2\le C\|h_j-h_k\|_2$. The limit $p$ satisfies $v-p\in H$. Subtract a tangential lifting from each gradient to obtain normal data, with the lifting itself in $H$. This avoids the special interface characterization in lines 1865–1887.

For the mixed stage use $W=V_{\Gamma,n}$ and antisymmetrized convection. Only interior solenoidal tests permit the usual integration by parts without wall flux. For the lifted stage use $W=V$ and $u=b+z$. In either case set $J=\overline W^{L^2}$. For increasing dense Galerkin spaces the $J$ projections have uniform error $a_k\to0$ on the unit ball of $W$ by compactness. Scalar derivative bounds in $L^{4/3}_t$ and diagonal extraction give uniform convergence of fixed projections. The tail costs $a_k\|u_n\|_{L^2_tW}$. Strong $L^2_tJ$ convergence and interpolation give strong $L^2_tL^4_x$ convergence. A common subsequence yields pointwise weak convergence and strong convergence almost everywhere in time. Additional work is needed for planar strong continuity.

Use one correction $z$ while the lifting goes from $v$ to $y$ in time $h$ and holds for $s$. Approximate $Dy-y\otimes y$ within $\xi$ in $L^2$ by a smooth compact tensor $S_0$, and set $F=\|\operatorname{div}S_0\|_2$. Then $\int_0^h\|Pb_t\|_2=\|P(v-y)\|_2<\rho$. For $K=\|v\|_{H^1}+\|y\|_{H^1}$ choose durations with $C_0[h(1+K^4)+s(1+\|y\|_{H^1}^4)]\le1/4$. Absorbing the supremum of $\|z\|_2^2$ gives
$$
\frac1s\int_h^{h+s}\|\nabla z\|_2^2\le C_2\left(\frac{\rho^2+h(K+K^2)^2}{s}+\xi^2+sF^2\right).
$$
Choose $\xi,S_0,F$ first, then $s,\rho$, and only after $v$ choose $h$. The second half of the hold contains a positive-measure set of times with strict $H^1$ accuracy and zero-trace difference. For initial preparation take $y=0$ and $\rho>\|Pv\|_2$, requiring only finite energy.

Finally, subtract an integrated energy growth bound $G$ and define $f(t)=\|z(t)\|_2^2-G(t)$ and $g(s)=\sup_{t\in[s,b]}f(t)$. The energy inequality gives $f=g$ almost everywhere. At continuity points of the decreasing envelope with equality, weak lower semicontinuity gives norm continuity and hence strong continuity. `AntitoneOn.countable_not_continuousWithinAt` leaves a full-measure set. A continuous lifting preserves this property.
