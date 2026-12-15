# An integrated proof for three remainder estimates

> This note records an earlier integrated estimate. The main proofs use the short-interval weighted integration in [Strong remainders](Remainder.md), including continuation, terminal bounds and verification of the physical loads.

In Sections 6, 12 and 15 a first-contact argument can be carried out by interval integration. Before the first time $Y$ reaches a large threshold, return to the last time it equals one. From then on $Y\ge1$, so $\int Y$ controls the interval length and offsets the large coefficient. This also preserves the dissipation scale in Section 6.

## Inputs and correspondence

On any closed prefix $[a,b]$ of a Galerkin solution's interval of existence, put

$$
 E=\mathcal E,\qquad Y=\|\nabla w\|_2^2,\qquad Q(t)=\int_a^t Y(x)\,dx.
$$

All three are continuous and initially zero, $Y\ge0$, and $E\ge\kappa\|w\|_2^2$ uniformly for $\kappa>0$. Section 6 allows $\kappa=1/4$. Suppose $b-a\le T$. Fix the amplitudes, frequencies, reference trajectory and domain first. The constants $A,C,D\ge0$ and $\kappa$ are independent of Galerkin dimension and small scale.

| Manuscript section and lines | $\rho$ | Correction coefficient | Stokes test remainder $r$ | Terminal $H^1$ error |
| --- | --- | --- | --- | --- |
| 6, 1417–1422, 1504–1510, 1550–1610 | $\delta^2$ | $\delta$ | $\delta$ | $O(\delta)$ |
| 12, 3420–3459 | $\varepsilon^2$ | $\varepsilon^3$ | $\varepsilon^{-2}$ | $O(\varepsilon)$ |
| 15, 4463–4469, 4510–4576 | $\delta$ | $\delta^{3/2}$ | $\delta^{-1}$ | $O(\sqrt\delta)$ |

Take $0<\rho\le1$. Enlarging $C$ to cover the squared negative-order residual yields the common scalar hypotheses

$$
 E'+\tfrac12Y\le C(E+E^3+\rho),\qquad
 Y'+Z\le A(Y/\rho+Y^3+r),\qquad Z\ge0,\quad\rho r\le1.
$$

For dissipation use $Z=c\|\mathcal A w\|_2^2$. For an upper bound alone one can drop $Z$. The terminal estimate also requires $Y'\le D(Y+Y^3)$ on a fixed final segment $[s,b]$ of length $\ell=b-s>0$ independent of $\rho$. Use this segment only after reaching the prescribed final time. The argument applies to smooth Galerkin solutions or the corresponding integrated inequalities.

## Modified energy and accumulated dissipation

Let $W=E+Q/2$. Inside an interval where $W<1$ and $W\le m$, we have $0\le E\le\min(m,1)$. For endpoints $u\le v$ this gives

$$
 W(v)\le W(u)+2C(v-u)m+C\rho(v-u).
$$

Put $P(t)=2Ct$, $F(t)=C\rho t$ and $N=\lceil4CT\rceil$. Partition so each increment of $P$ is at most $1/2$. If $m$ is the maximum on a piece, integrate from the left endpoint to the maximum to obtain $m\le2(W(u)+F(v)-F(u))$. Iterating and using monotonicity of $F$ gives, even at first contact with one,

$$
 W(t)\le2^NC(t-a)\rho\le L\rho,\qquad L=2^NCT.
$$

Thus $L\rho<1$ excludes contact. Consequently $Q(b)\le B\rho$ with $B=2L$, and $\sup\|w\|_2^2+Q(b)\le(L/\kappa+B)\rho$. The exponent depends only on $C,T$.

The theorem `stability_by_increments` allows continuous nondecreasing $P$, nondecreasing $F$ and nonzero initial energy, giving $W(t)\le2^N(W(a)+F(t)-F(a))$. For the strong perturbation in Section 7, lines 1820–1836, one can take $P'=C(2+\|U\|_{H^2}^2)$ and $F'=C\|f-g\|_2^2$ while the squared perturbation gradient stays below one. Integrability and the difference equation require separate proofs.

## Last crossing of one and first contact with a large threshold

Choose $K=2+3AB$ before restricting

$$
 0<\rho\le\frac1{1+L+K^2}.
$$

This guarantees $L\rho<1$ and $\rho K^2\le1$. If $t$ is the first time $Y=K$, continuity and compactness give a last $u<t$ with $Y(u)=1$ on $[a,t]$. Then $1\le Y\le K$ on $[u,t]$. Write $q=Q(t)-Q(u)$. Since $t-u\le q\le B\rho$, integrating the Stokes inequality gives

$$
 \rho(Y(t)-1)\le A\bigl(q+(t-u)+\rho K^2q\bigr)\le3AB\rho.
$$

Hence $Y(t)\le1+3AB<K$, a contradiction. No prior continuation to the target time is needed.

Restoring the original $r$ gives $Y(b)+\int_a^b Z\le2AB+(b-a)Ar$. Section 6 has $r=\delta$, hence uniform dissipation in $\delta$. The other two bounds can depend on the fixed small parameter but remain independent of Galerkin dimension. Replacing $r$ prematurely by $1/\rho$ loses this distinction.

An alternative differentiates $\rho Y^2$. Whenever $Y\le K$, one has $\rho(Y^2)'\le6AKY$, so first contact requires $K^2\le6ABK$. This variant chooses $K=1+6AB$ before restricting $\rho$. Keep the two thresholds separate.

## Terminal error

Choose a minimum point $u$ of $Y$ on $[s,b]$. Then $\ell Y(u)\le Q(b)-Q(s)\le B\rho$. Integrate to the endpoint using the uniform bound to find

$$
 Y(b)\le Y(u)+D(1+K^2)(Q(b)-Q(u))
 \le B\bigl(\ell^{-1}+D(1+K^2)\bigr)\rho.
$$

With the full Sobolev norm this yields

$$
 \|w(b)\|_{H^1}\le
 \sqrt{L/\kappa+B\bigl(\ell^{-1}+D(1+K^2)\bigr)}\,\sqrt\rho.
$$

Section 15 compares $u$ to the fixed slow trajectory $U$, so add the terminal difference between $U$ and $U_*$. Membership of the terminal error in $V$ further uses homogeneous traces and zero divergence.

## Lean verification

These modules share the namespace `NavierStokes.Energy`.

| Module | Individually compiled and audited results |
| --- | --- |
| `BootstrapAlgebra` | Pointwise inequalities for two weights, final multiplier, Stokes constants and square-multiplier parameters |
| `BootstrapBarrier` | First-contact exclusion by `below_barrier` and partition estimates in `stability_by_increments` |
| `BootstrapIntegrated` | `modified_energy_integrated`, `uniform_h1_integrated` and `terminal_h1_integrated` from interval inequalities |
| `BootstrapPrimitive` | `primitive_upper` and three differential versions using $Q'=Y$ and the mean value theorem |
| `IntegratedDissipation` | `integrated_constants` for uniform choices, `stokes_dissipation_primitive` retaining $r$ and `remainder_bounds_primitive` for prefix energy, gradient, dissipation and conditional terminal estimates |
| `Bootstrap` | Direct interval integration for the square multiplier in `uniform_h1`, time weight in `terminal_h1` and `stokes_dissipation` |
| `BootstrapModified` | `modified_energy` and `remainder_bounds` using the exponential weight and square multiplier with a second set of constants |

In the mean value theorem version, Lean's $Z$ is a primitive of the dissipation rate above, with $Z'=c\|\mathcal A w\|_2^2$ and $Z(a)=0$. Treat $Q,Z$ as two extra scalar variables for `remainder_bounds_primitive`. The square multiplier version uses $L=(b-a)e^{2C(b-a)}C$ and integrates $((t-s)Y(t))'$ directly. Both arguments require only continuity on the closed interval, differentiability on the interior and the scalar inequalities.

Lean checked these results with only `propext`, `Classical.choice` and `Quot.sound`. Recheck both combined conclusions from the repository root.

```bash
lake build NavierStokes.Energy.IntegratedDissipation NavierStokes.Energy.BootstrapModified
lake env lean --stdin <<'LEAN'
import NavierStokes.Energy.IntegratedDissipation
import NavierStokes.Energy.BootstrapModified
#check NavierStokes.Energy.remainder_bounds_primitive
#print axioms NavierStokes.Energy.remainder_bounds_primitive
#check NavierStokes.Energy.remainder_bounds
#print axioms NavierStokes.Energy.remainder_bounds
LEAN
```

The concrete modified energy's positivity, residual and Stokes estimates, dimension-independent constants, continuation, compactness and passage of terminal control to the limit belong to the PDE analysis. These scalar checks alone do not establish a main theorem.
