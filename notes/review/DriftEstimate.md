# Uniform drift estimates and global graph solutions

The review found no circular use of the limit equation in either module below. The result requires $y\in\overline V$, a continuous operator path $B(t):L^4\to V'$ and a square-integrable load $g$.

| Module | Git blob |
|---|---|
| `Energy/DriftEstimate` | `6f0bf595981135347abb4b6505200764b52a545c` |
| `Energy/DriftSolution` | `0f7bd9e9dda3622ca7f8013b056b8e88ec3b0a8d` |

## Bound independent of the Galerkin dimension

Put $q=\nu/\mathrm{graphFactor}>0$, $Y=\|y\|_2^2$, $m=\|u\|_2^2$ and $f=g+B(t)z$, with $z$ the graph lift of the trial solution. Let $F,G,R,M$ be the integrals from $a$ to $t$ of $\|f\|_{V'}^2,\|g\|_{V'}^2,\|z\|_V^2,m$, respectively. The exponent $1-d/4>0$ in dimensions two and three gives absorption on the unit graph sphere for small velocity mass. The complementary range uses the operator norm and a positive mass lower bound. Homogeneity and continuity of $B$ on a compact interval make the estimate uniform.

The bounds $m+qR\le Y+F/q$ and $F\le2G+q^2R/2+CM$ imply
$$
F\le qY+4G+2CM,\qquad m\le2Y+4G/q+2CM/q.
$$
`mass_integral_le` applies Grönwall to $M$ with $M(a)=0$ and $G(t)\le G(b)$. No division by $C$ is needed. Taking the square root of the resulting bound on $F(b)$ gives `driftForce_bound`, including the degenerate interval.

## Limit and evidence

At $\nu=1$, `solveDrift_global` uses each finite solution's own force in `variable_subsequence`. Graph bounds and strong velocity convergence yield strong $L^2_tL^4_x$ convergence through `path_four_tendsto`. On that subsequence the loads converge strongly to $g+Bz$. The weak equation and energy inequalities from the initial time and almost every later time pass to the limit. Pressure, boundary conditions and the particular affine lift require separate arguments.

Both files recompiled independently in order with existing dependencies. Axiom checks on `VEmbedFour_sq_absorb`, `driftForce_sq_le`, `driftForce_bound` and `solveDrift_global` showed only `propext`, `Classical.choice` and `Quot.sound`.
