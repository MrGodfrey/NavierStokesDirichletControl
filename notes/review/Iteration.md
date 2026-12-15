# Summation, one-step exponents and modified energy

At `373e3a12d25b5ab9e77e2f150bf47124439d221f`, Lean 4.36.0 checked 93 public theorems from existing objects. The sources and `Iteration/Chain` and `Iteration/Traces` matched the commit. Every axiom list was a subset of `propext`, `Classical.choice` and `Quot.sound`. This historical review established the numerical schedule, smooth summation, exponent calculations and abstract energy identities. The PDE estimates, pressure and limiting equations required separate steps.

| Module | Blob prefix | Public theorems |
|---|---|---:|
| Iteration/Schedule | `3b636896d0` | 1 |
| Iteration/Steps | `e6818cf2c7` | 9 |
| Iteration/Limit | `2b17d5dcbb` | 2 |
| Iteration/Smooth | `a905c48dbe` | 3 |
| Iteration/Exponents | `4dfa07a709` | 35 |
| Iteration/ScalarGain | `96326b2dd5` | 17 |
| Energy/Smoothing | `39b272b35a` | 21 |
| Energy/SmoothingDeriv | `100dd7036b` | 5 |

## A schedule for arbitrary positive gains

For [the paper](../../paper/main.tex), lines 2879–2952, `schedule_exists` takes $L>0$, $p_m>0$ and real $C_m$. The radius is chosen after these constants and before the initial datum. A uniform positive lower bound on $p_m$ is unnecessary.

Set $n=N+j\ge16$, $h_j=n^{-2}$ and $r_j=e^{-n^{10}}$. Choose the largest $m_j\le n$ with $C_{m_j}\le n$ and $np_{m_j}\ge1024$. A sufficiently large $N$ makes order zero admissible at every step and $\sum h_j<L$. Each fixed order eventually qualifies. The cost exponent is at most $n^9$ and $(n+1)^{10}-n^{10}\le1023n^9$. Thus the next error is bounded by $r_{j+1}$ and the controlled norms by $e^{-n^{10}/16}\le h_j$.

`Schedule.run` needs estimates uniform over $0\le t$, $0<h\le1$, $t+h<L$. One witness must control every order $k\le m$. Endpoints lie in $V$ with the full graph norm, while intermediate boundary-driven velocities can have nonzero trace. Fix a common compact spatial support before selecting the steps. `Schedule.glue` sums the zero-extended controls. The accumulation point may belong to the closed support even though every derivative vanishes there. Boundary controls admit a compact tubular extension whose intersection with the wall lies in the patch. A continuous ambient function supported only on the wall would vanish identically. Preserve the surface Jacobian in local coordinates and change the sign when passing from inward to outward normal.

Matching traces yield continuity at finite joins. The bound $h_j\to0$ handles the accumulation point and $\sum h_j^2<\infty$ gives the squared-integral estimates. A velocity with nonzero endpoint cannot be extended by zero and then differentiated without boundary terms. For a time test, the identities
$$
\mathrm{bulk}_j+\mathrm{trace}_{j+1}=\mathrm{trace}_j,\qquad
|\mathrm{trace}_j|\le\sup_t\|\psi(t)\|_2r_j
$$
telescope. Absolute integrability must be proved before summing, since opposite values $\pm h_j^{-1}$ on half-intervals give zero integrals with divergent absolute sum. The product estimate at lines 979–982 bounds the per-step linear, viscous and nonlinear contributions in $L^2_tL^2_x$ by $C(h_j+h_j^2)$. For strong pieces one can recover pressure from a residual in $H^\perp$ via the inverse gradient on mean-zero $H^1$ functions, using solenoidal density and Poincaré. At Leray–Hopf regularity a distributional argument is needed.

## One-step exponents

For lines 2702–2869, 3505–3589, 3680–3829 and 4595–4779, first fix $m$ and $k=1/\alpha$, then the finite derivative loss $N$. Take $q=\alpha/(16(N+1))$, $\delta=r^\alpha$ and $\sigma=ch r^q$. In the spatial row $B$ denotes $B_*$ and $N$ denotes the paper's $N_0$, distinct from the frequency $\delta^{-1}$.

| Case | $1/\alpha$ | $p$ | Exponent of $r$ in $B$ | Combined and contraction losses | Endpoint bound |
|---|---|---|---|---|---|
| Planar | $8(m+1)$ | $q$ | $1/2-Nq$ | $2(m+1),2$ | $r\sigma+B\delta^{2k}+B^2\sqrt\delta+B^3$ |
| Spatial | $64(9m+9)$ | $q$ | $1/2-\alpha/2-Nq$ | $9m+8,8$ | $r\sigma+B\delta^{2k}+B^2\delta^{3/2}+(B\delta^{-8})^3$ |
| Normal | $16(m+2)$ | $q/2$ | $1/2-Nq$ | $2m+5/2,5/2$ | $r\sqrt\sigma+B\delta^{2k}+B^2\sqrt\delta$ |

The identity $(N+1)q=\alpha/16$ gives quadratic exponents $1+\alpha/2-2Nq>1+p$. The control exponents exceed $1/8,3/8,1/4$ respectively. The cubic spatial term retains the full $\delta^{-24}$ loss and has exponent above $9/8$.

Choose $0<c\le1$ within the smoothing range and a nonnegative exponential coefficient in the amplitude bound. This ensures $\sigma<1$ and $r\le B^2$. The latter fails for planar $N=0,D=-1,h=1$. In the normal case $B\le\delta^{5/2}$ implies $B^4\le B^2\sqrt\delta$ and $B^2\sqrt\delta+B^4\le2B\delta$. Spatial frequency separation requires $\delta_0^6\max_j n_j\le1/2$. Fix all PDE constants before enlarging $C_m$. The scalar inequalities presuppose a single solution and control satisfying both cost and endpoint bounds.

## Modified energy

At lines 1477–1560, 3343–3354 and 3430–3445 project $(f,0)$ onto the closed graph $\{(w,\delta\nabla w):w\in V_*\}$ in the full ambient space. Its first component $S$ is a self-adjoint contraction, generally without idempotence. For $w\in V_*$,
$$
\|w-Sw\|_2\le\delta\|\nabla w\|_2,\qquad
Sf\in V_*,\qquad \|\nabla Sf\|_2\le\delta^{-1}\|f\|_2.
$$
Finite-dimensional graphs are complete. The full graph also needs closedness of the weak gradient, zero-trace constraint and solenoidal subspace.

Let $B=M_s$ be symmetric, $A=M_c$ and $R$ the slow derivative of $M_s$. With $\tau\delta\omega=\delta^{-1}$, $|\tau\delta|\|B\|\le1/4$ and $h=2\tau\delta S(BSw)$, the cancellation estimate is
$$
\left|\mathcal E'-\langle w_t,w+h\rangle-\delta^{-1}\langle Aw,w\rangle\right|
\le 2\|A\|\|\nabla w\|_2\|w\|_2+|\tau\delta|\|R\|\|w\|_2^2.
$$
Section 6 uses $(\delta,1,\delta^{-2})$ for graph scale, $\tau$ and $\omega$. The torque correction uses $(\varepsilon,\varepsilon^2,\varepsilon^{-4})$ and physical layer thickness $\varepsilon^2$. Differentiability in operator norm and differentiable Galerkin paths justify the calculation. A generic $V'$ time derivative is insufficient.

For the compact modes at lines 3654–3672 take $\lambda=\delta^4$ and phase speed $\delta^{-8}$. With $f=\partial_\vartheta^{-1}g$, the correction $-\lambda^2S_\lambda f$ has gradient norm at most $\lambda\|f\|_2$. Testing against the full graph gives a remaining error $\lambda B_*\delta^{-1}=B_*\delta^3$, absorbed by $B_*\delta^{3/2}$.
