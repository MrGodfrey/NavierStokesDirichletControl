# Weighted regularity of the adjoint

[Lines 2599–2685](../../paper/main.tex#L2599-L2685) motivate a bound on higher-order energy by an arbitrarily small multiple of weighted global mass. The passage to local observation also needs pressure traces, local Carleman estimates and absorption. See [Observation](Observation.md).

## Equation and direction of time

`Temporal` subtracts the time derivative of the embedded velocity and the velocity itself from the drift to form the elliptic load. This cancels the identity term of the full form. `Solution.elliptic` uses continuity for each fixed test to pass from almost every time to every interior time. `Domain.linear_load_stokes` uses stationary uniqueness.

`Drifts` subtracts two product divergences in the forward problem. Zero-trace integration by parts and index exchange in `Adjoint` give the symmetric gradient in the backward problem without a divergence hypothesis on the background. `Background.dual` uses time reflection. On the slab the coefficient is evaluated at $a+\ell-t$ and
$$
\partial_t w-\Delta w+\nabla\pi=(Dw+Dw^\top)B .
$$
The chain rule changes the derivative sign without rescaling time. For dimensions two and three `smooth_solution` identifies the representative at each interior time, with zero wall velocity, mean-zero pressure and divergence zero up to the wall. The data lie in `VGraph`. No higher compatibility at the time endpoints is imposed.

## Weights and uniformity

Set $r=\kappa(\ell^4+\ell^8)/[t(\ell-t)]^4$, $A(L,r,u)=r(e^{10L}-e^{L(8+u)})$ and $\theta=e^{-2A(L,r,0)}$. The higher energy and mass weights are $\theta/r^2$ and $\theta r^3$. Both depend only on time. The observation weight $e^{-8A(L,r,1)+6A(L,r,0)}X^{16}$ enters separately.

Fix the domain, smooth background and window $[p,q]$. Obtain $M,C$ with $C\ge1$. For $\varepsilon>0$ and $L\ge8$, put $K=1+2M^2$. Choose $\delta>0$ with $(K+1)\delta\le1/4$ and $64CK\delta\le\varepsilon$. Then set
$$
\kappa_0=\max\left(272,\frac{4^4(K+|2(e^{10L}-e^{8L})|+7)^4}{\delta^2}\right).
$$
The estimate holds for every $\kappa\ge\kappa_0$, $p\le a$, $a+\ell\le q$, $0<\ell\le1$ and homogeneous adjoint solution. The application needs such a nonempty interval.

`Jets.Represents` uses squared $H^3$ norms of velocity and pressure, $H^2$ of the velocity derivative and $H^1$ of the pressure derivative. `WeightedRepresent` commutes time differentiation with the bounded Stokes maps. `WeightedSpace` lifts the load through $H^1$ and $H^2$ with constants fixed before the subinterval.

## Integration and evidence

`WeightedTest` retains the coefficient derivative in the differentiated equation. `WeightedAlgebra` and `WeightedFactors` combine both tests with cutoffs $\theta\sqrt r(1-a/t)^2$ and $\theta r^{-2}(1-a/t)^4$, where $a$ now denotes an auxiliary endpoint. In `Pair.compact` the left flux is zero and the right flux nonnegative. On $[s,b]$ take $a=s/2$ so the fourth power is at least $1/16$. `Pair.estimate` and `Heat.open_estimate` exhaust the open interval and prove integrability. `mass_integrable` separately controls the right side using continuous mass. Endpoint changes use null sets.

The import graph for `Background.weighted` required no local observation or control premise. Cached single-threaded builds of `NavierStokes.Linear.Weighted` and `NavierStokes.Linear.SmoothingInterior` succeeded. The 101 public declarations below used only `propext`, `Classical.choice` and `Quot.sound`. Counts exclude private helpers and generated projections.

| Linear module | SHA-256 | Declarations |
|---|---|---:|
| Temporal | `ab632d7bf28f9facebb68ac8b001edc7b42c3b11150db68ed57e57c99fea65ba` | 5 |
| Adjoint | `40371698f771ad03790d5591c2a8f664a6c83b7dd92b889d9add55f531b09e19` | 6 |
| Classical | `59ddd2b574a56bd81cf7536546fe40b6244c68a1992fd7dbb2ff000b10f5c47d` | 5 |
| Weighted | `fa3fb849cc4c22d84f058c37026e61e92ce7431f8ad74805565f392cee58e075` | 1 |
| WeightedAlgebra | `8409428b9339b486c66fcd48829ad65fd4d3b0b5bf570094cd85828e7a1ef85d` | 5 |
| WeightedDrift | `dfd3d5db2adcb35fcfb8f20488ff230b59ee814a47f17a360e60a6d555270aae` | 4 |
| WeightedEstimate | `8ba5f6273ec14a42cf80546efdd71c391eea8735d026719cf3eca9f3b09e187c` | 4 |
| WeightedFactors | `f0b1e034762dcc14cf6bde4c5b85f88933f94d8aee45862ea02734812cd57ed2` | 11 |
| WeightedGoal | `b50a113ea244696726ab6882294f563c9da7455d4620f83df5e5ea10ab005c36` | 8 |
| WeightedInterval | `3c9d4fe955ea05b32fe78d67b72466d3c8f9cab14ac1bc190c43ede2c37c39f8` | 12 |
| WeightedJets | `daa07d3d3d314a79e702c1e2e95122c3b7bcd75aa0498fe7b73eec21a35ca3d3` | 7 |
| WeightedLoad | `e63636d94fbee146047bd4482abd329a6c0c96709932156cbf384305006f5564` | 7 |
| WeightedRepresent | `198f291c42d4e197a837cb94c7daa1de97e11985bcfc3488154998f5a2868f6d` | 3 |
| WeightedSpace | `a4ff84a3f0bd67245f2e56620564eef714684068d434def3f2bf84ae731580e6` | 1 |
| WeightedSpeed | `2d3b0e8691df66c0b07bb98cac25529799bcdb6269a1ed65e822090f5b362f2c` | 16 |
| WeightedTest | `d83e0196a1c1608d1cab8514a7ac223229e7bf817346cd4e998dd3fb4f405d6b` | 6 |
