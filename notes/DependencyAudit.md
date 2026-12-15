# Initial dependency survey and scope of alternative arguments

> This historical note records the original search and proof obligations at that stage. All four main theorems have since been proved. See the [independent semantic review](review/DefinitionAudit.md) for the final definitions and dependencies.

The survey used Mathlib 4.36.0. Source searches located the declarations below. The root imports and `tools/check.sh` determine what the project actually builds. Negative search results are limited to that survey.

## Available foundations

- `Mathlib.Analysis.Distribution.Distribution` provides distributions on open sets, directional derivatives, `Distribution.ofFun` and `Distribution.ofFun_injective`. Weak derivatives require local integrability to exclude the default zero distribution for nonintegrable functions.
- `Mathlib.MeasureTheory.Function.L2Space` provides real Hilbert spaces of almost-everywhere equivalence classes. The design uses `volume.restrict` and spatial $L^2$ classes at each time, with pointwise time values.
- `Mathlib.Analysis.Distribution.Sobolev` provides whole-space Fourier and Bessel potential characterizations. Domain $H^1$ uses a weak derivative graph to retain boundary conditions. `Mathlib.Analysis.FunctionalSpaces.SobolevInequality` was a candidate for embedding estimates.
- Minimum-distance and projection tools in `Mathlib.Analysis.InnerProductSpace.Projection` support Leray projection and variational smoothing. Strong existence, traces, compactness, Stokes regularity and control costs needed separate verification. The survey found no complete domain Navier–Stokes or Carleman observability theorem.

## First reductions

1. In Section 8, `Control.switch_parameters` chooses decomposition error $\xi$, then holding duration $s$ and projection radius $\rho$ for a given regular-part norm $F$, and finally ramp duration $h$ using the incoming size $K$. This early result assumed a ramp factor $B\le2$ and initial error estimate. The exponential bound and physical weak energy inequality were separate inputs.
2. `Energy.BootstrapAlgebra` proves scalar differential estimates before threshold contact, integrating factors and terminal time-weighted algebra. Derivatives, integrals, Galerkin approximation and control residuals required separate connections.
3. `Stress.Symmetric` reduces three-dimensional stress divergence to coordinate primitives, Fubini and integration by parts. Lean verifies the antisymmetric correction, preservation of divergence and symmetry. In the plane only one horizontal row is prescribed and symmetry completes the other.
4. `Stress.Waves`, `Planar`, `Frame` and `Assembly` use integer frequencies and explicit linear coefficients in place of a generic rotation. Polynomial amplitudes avoid square roots. For $M=\sum_l m_lu_l\otimes u_l$, $\sum_lu_l\otimes u_l=\kappa I$ and $\chi M=M$, put $a_{kl}=m_k/2+\chi\mathbf1_{k=l}$. Summation gives

   $$
   \sum_{k,l}a_{kl}^2u_l\otimes u_l=M+\kappa\left(\chi^2+\sum_km_k^2/4\right)I.
   $$

   Here $\kappa=18$ in dimension two and $36$ in dimension three. Denote the parenthesized scalar by $r$ and subtract $\kappa r/2$ from the pressure. Extra finitely many modes simplify smoothness estimates and remove the choice of a common upper bound.
5. `Stress.Potential` cancels complex phases and odd powers exactly and proves the pressure and force identities. `Stress.Remainder` gives an $N^{-2}$ bound for any nonnegative, subadditive and positively homogeneous functional. Realizing differential operators, compact support and derivative bounds on smooth fields remained essential to the full `lem:compactstress`.

## Frequencies, terminal traces and good times

Section 6 sets $t_j=\sqrt{n_j}z/\sqrt2$. When $n_{j+1}\ge4n_j$,

$$
 2t_j^2e^{-t_j}\le\frac{24}{1+t_j}-\frac{24}{1+2t_j}
 \le\frac{24}{1+t_j}-\frac{24}{1+t_{j+1}}.
$$

Use just the first bound for the last term. The theorem `Layers.separated_frequency_sum` gives the uniform constant 24 for any such finite sequence including $z=0$. No upper bound on frequency ratios is needed.

In `Energy.StrongTimes` take $f=\|u\|^2-G$ with continuous work primitive $G$. Initial energy bounds $f$ above. Put $g(t)=\sup_{s\in[t,b]}f(s)$. At every admissible starting time $t$ one has $f(t)=g(t)$. The monotone function $g$ has only countably many discontinuities. At the remaining good times, weak continuity and contact with the upper bound yield strong continuity. Physical solutions must supply integrable work and almost every starting time.

`Control.RampHold` includes the exponential factor and selection in the second half of the hold. Strong continuity and the terminal spatial estimate must hold at the same good time. `Control.ShortTime` and `Control.BoundaryTiming` need interior strong solutions and boundary weak solutions strongly continuous at both ends, respectively. Perturbed data cannot be assumed to satisfy higher compatibility conditions.

`Stress.Scale` and `Stress.ExternalMoments` establish recovery from normalization, two-frequency selection and polynomial positive-cone identities. Uniform perturbed inverses and the first moment formula for the physical layer require additional work. See the [algebra review](review/Algebra.md).

## Uniform perturbations, scheduling and compactness

Given positive-cone coverage, `Stress.Perturbation` supplies a strictly positive kernel vector and surjectivity, then a uniformly bounded right inverse and uniformly positive kernel vector for the two-frequency perturbation at small parameters. The boundary calculation must establish the original cone coverage. `Stress.SmoothGrowth` accounts for the Leibniz expansion of mixed directional derivatives and frequency powers before specialization to smooth functions.

In `Iteration.Schedule` take $n=j+N$, $h_j=n^{-2}$ and $r_j=\exp(-n^{10})$. At step $j$ choose the largest $m\le n$ with $C_m\le n$ and $np_m\ge1024$. Every fixed order eventually qualifies, so the order tends to infinity without assuming $\inf p_m>0$. Total time can be less than any given positive number. The bounds give a summable $h_j$ for strong norms and control derivatives and the next radius $r_{j+1}$ for the error. The latter cancels time boundary terms across infinitely many pieces in `Iteration.Limit`. Actual solutions must realize these bounds and the piecewise integrals must agree with the global integral.

For increasing dense approximation spaces and contractive projections, `Energy.CompactTails` proves operator norm convergence after composition with a compact embedding. It assumes no contractivity in the strong space. Geometric compactness, finite-dimensional dynamics and the limit equation are separate steps. See [SingleInterval](SingleInterval.md) for the alternative trace argument.

## Concrete realizations at the time of the survey

- `Spaces.Domain` uses finite-dimensional Euclidean spaces, local smooth defining functions and a one-sided domain condition. Nonempty relatively open patches have unrestricted edges. `Spaces.Sobolev` embeds restricted Lebesgue $L^2$ injectively into distributions, proves uniqueness of weak gradients and controls $L^2$ by the full graph norm. See the [draft review](review/TargetsDraft.md) for the early version before syntax and import corrections.
- `Energy.AlmostEverywhere` derives almost-everywhere strong continuity from integrable work, weak continuity and energy inequalities. `Control.GoodTimes` connects a full-measure good set and integrated squared gradients to the lower bound required by `SingleInterval`. `Energy.SmoothingDeriv` differentiates the modified energy for scaled Hilbert graph projections. See [GraphSmoothing](GraphSmoothing.md) and the two [integrated estimates](IntegratedBarrier.md).
- `Stress.SmoothSpaceTime` constructs two- and three-dimensional potentials, waves and pressure from smooth compactly supported symmetric tensors with prescribed horizontal row divergence. `Stress.SmoothScale` proves scaled mixed derivative and remainder bounds for the same witnesses. Constants may depend on the normalized data and do not imply uniformity over changing data or all time scales. `Stress.PeriodMean` cancels two-frequency torque by period integration given the tangential operator's geometric identity and a reachable potential lacking rotational invariance.
- `Iteration.Smooth` extends each piece by zero and sums in ambient space-time, giving smooth compact support even at accumulation. Boundary control additionally requires extension from charts. `Iteration.ScalarGain` combines smallness and powers at three parameter scales, with the PDE estimates as separate inputs.
