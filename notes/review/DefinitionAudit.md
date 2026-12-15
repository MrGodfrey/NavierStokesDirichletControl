# Semantic review of Theorems 1.1–1.4

The review at `92ae4388cb86a0b70c2be120eb4d03b3ef1e925e` found that all four closed Lean statements preserve the hypotheses and conclusions of the [paper](../../paper/main.tex). Lean 4.36.0 was used to inspect the compiled statements and definitions.

## What the statements require

[Targets](../../NavierStokes/Equations/Targets.lean) uses the following quantifiers.

| Paper | Conditions and conclusions |
|---|---|
| [1.1](../../NavierStokes/Theorems/BoundaryTracking.lean), lines 158–168 | For each patch, $0<\tau<T$, free solution and $L^2_\gamma$ datum, a normal control with zero body force tracks that solution at every time in $[\tau,T]$. For $H$ data a smooth control may be chosen with compact support in $(0,\tau)\times\Gamma_0$ for every nonempty relatively open subpatch. |
| [1.2](../../NavierStokes/Theorems/BoundaryDensity.lean), lines 206–219 | For $x,y\in L^2_\gamma$ and $T,\eta>0$ the trajectory is strongly continuous at $T$ and has $L^2$ error below $\eta$. For $y\in V_{\Gamma,n}$ the same error belongs to $V$ and has full $H^1$ norm below $\eta$, hence the terminal velocity has exactly the target trace. |
| [1.3](../../NavierStokes/Theorems/InteriorTracking.lean), lines 224–253 | Any unit vector $e$ is fixed before the nonempty interior open set $\omega$. For each $H$ datum and free trajectory, a Leray–Hopf solution with force $\zeta e$, $\zeta\in C_c^\infty((0,\tau)\times\omega)$, agrees with that trajectory pointwise in time on the closed tail. |
| [1.4](../../NavierStokes/Theorems/InteriorDensity.lean), lines 257–266 | For the same choices of $e,\omega$, any $H$ data and $T,\eta>0$, the scalar control has compact support in $(0,T)\times\omega$. The same solution has strict $L^2$ error below $\eta$ and, for $y\in V$, strict $H^1$ error below $\eta$. |

Oblique controls, controlled reference trajectories and additional intervals of strong regularity in the surrounding remarks lie outside this comparison.

## Definitions

[Domain](../../NavierStokes/Spaces/Domain.lean) uses a bounded connected open subset of Euclidean space in dimension two or three. Smooth local defining functions specify the interior by their negative side and the outward normal by the normalized gradient. No topology or patch-edge condition is added. Volume and time use restricted Lebesgue measure. The positive dimension-dependent surface normalization preserves zero flux and almost-everywhere statements.

[Sobolev](../../NavierStokes/Spaces/Sobolev.lean) defines weak derivatives on the open domain. The norm includes the velocity and all derivatives. [Trace](../../NavierStokes/Spaces/Trace.lean) distinguishes testing against gradients supported inside the domain from testing against ambient gradients, which also imposes zero weak normal trace. Smooth restriction graphs close in $H^1\times L^2(\partial D)$, independently of any bulk representative. The trace kernel is $H^1_0$. The admissible space is the $L^2$ closure of the unrestricted trace class. [TangentDensity](../../NavierStokes/Spaces/TangentDensity.lean) proves equality with the normal closure and [HDensity](../../NavierStokes/Spaces/HDensity.lean) proves $\overline V=H$.

[Weak](../../NavierStokes/Equations/Weak.lean) uses one scalar distribution $p$ on the open cylinder. With unit viscosity the tested component equation is
$$
\iint(-u_i\partial_t\phi-\sum_j u_i u_j\partial_j\phi-u_i\Delta_x\phi-f_i\phi)=p(\partial_i\phi).
$$
Both integrals require integrability. [Recovery](../../NavierStokes/Pressure/Recovery.lean) relates this to solenoidal tests. Weak continuity on the closed interval fixes endpoint values. The velocity and gradient lie in the time-dependent square-integrable graph. Normal controls have a square-integrable $H^1$ lifting of the scalar trace, zero total flux and vanishing trace off the patch. An exact terminal trace concerns $u(T)$, independent of a pointwise choice for $g(T)$.

Free solutions are unforced Leray–Hopf paths. They have strong initial continuity, weak continuity, the energy spaces and an energy inequality from time zero and almost every later starting time to every subsequent endpoint. [RegularWindow](../../NavierStokes/Strong/RegularWindow.lean) selects a smooth subinterval in any positive-length window of the given path. Tracking resumes its actual continuation without assuming global regularity or uniqueness in three dimensions.

## Dependency evidence

Private proof traversal with `getUsedConstantsAsSet` found no missing project theorem bodies, unsafe dependencies or examples. Each root used only `propext`, `Classical.choice` and `Quot.sound`. Counts overlap and include generated auxiliaries.

| Root | Project constants | Theorem bodies | Modules | Other roots reached |
|---|---:|---:|---:|---|
| `boundaryTracking` | 13596 | 11298 | 1157 | None |
| `boundaryDensity` | 13780 | 11460 | 1172 | `boundaryTracking` |
| `interiorTracking` | 13401 | 11071 | 1100 | None |
| `interiorDensity` | 9963 | 8240 | 779 | None |

[DomainAudit](../../NavierStokes/Examples/DomainAudit.lean), included later, checks the gradient and pressure equivalences, a nonzero normal target and the terminal trace. [Interior](../../NavierStokes/Examples/Interior.lean) tests tracking a nonzero rotating flow from rest. The source list excluding examples had SHA-256 `9849e4ad109cb2cfbaf611a5e2ef2a3011d0ec2aeea3feda0ad30ac7cfb87e84` under the following command.

```sh
git ls-tree -r HEAD -- NavierStokes | grep -v 'NavierStokes/Examples/' | sha256sum
```
