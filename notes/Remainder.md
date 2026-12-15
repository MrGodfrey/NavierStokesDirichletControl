# Strong remainder estimates in Sections 6, 10 and 15

Let $i:V\to H$ be a compact injection from the form space into the mass space. With $v=i^*q$ and $(iv)'=p$ the projected Hilbert-space problem reads

$$
 p+q=f+Bv-N(v,q).
$$

The full physical $H^1$ norm includes mass, so $B$ includes a mass term. The vector $q$ is the full force minus the time derivative and may have a gradient component. See `Remainder/Evolution`, `Local` and `Continuation` for strong solutions and local existence. In `Form`, Stokes maximal regularity on each prefix gives absolute continuity of $Y=\|v\|^2$ and $Y'=2\langle p,q\rangle$. Continuation needs only a terminal strong norm bound on every prefix of existence. Local existence times may depend on the norms of the fixed data.

## Common smoothing scale

Write $\sigma$ for the smoothing scale, $\delta$ in Section 6 and $\sqrt\delta$ in Section 15. Take the fast strain primitive $P$ to be $M_s$ and $\delta M$, respectively. Then $P'=R+\sigma^{-2}A$ with fast strain $A$. All three operators are uniformly bounded and $P$ is self-adjoint. The assumptions `FastBounds` require $B$ to have norm $O(\sigma^{-1})$ with

$$
 \langle Bv,iv\rangle+\sigma^{-1}\langle Aiv,iv\rangle
 \le Y/8+C\|iv\|^2.
$$

The residual needs only a full norm of order $\sigma^{-1}$ and a form dual norm of order $\sigma$.

Orthogonally project $(u,0)$ onto the closed subspace $\sigma x=iv$ of $H\times_2 V$. Its first component gives a self-adjoint smoothing operator $Su$. `Correction` and `Absolute` prove absolute continuity of the modified energy

$$
 E=\|iv\|^2/2+\sigma\langle P S(iv),S(iv)\rangle.
$$

After differentiation the correction involving $p$ corresponds to an admissible boundary-preserving test $z$ with mass and strong norms of orders $\sigma\|iv\|$ and $\|iv\|$, respectively. The other leading term cancels the fast strain up to $O(\|v\|\|iv\|)$. `Fast` and `MassRate` use the trilinear bound $O(Y\|z\|)$ and absorb it when $\|iv\|$ lies below a fixed threshold. A first-contact argument and weighted integration in `Mass` yield

$$
 \|iv(t)\|^2/4+\int_a^t Y/2\le\exp(\mathrm{massGrowth}(C)T)\sigma^2.
$$

## Strong norm and parameter order

Choose a cap from $C$ and the maximum interval length $T$. Before the first time the strong norm reaches that cap, `Strong.Relative` supplies $K$ such that $\|N(v,q)\|\le\|q\|/4+K\|v\|$. Then take $\sigma$ small enough for $\sigma K\le1$ and the mass threshold above. `Rate` and `Control` give

$$
 \sigma^2Y'\le2C^2+2(C+1)^2 Y.
$$

On $[\max(a,t-\sigma^2),t]$, `Average` uses the factor $r-(t-\sigma^2)$. The weighted product vanishes at the start and equals $\sigma^2Y(t)$ at the end. Integration and the dissipation bound give strictly less than the squared cap times $\sigma^2$, excluding first contact. Thus $K$ and the cap do not depend circularly on each other. On a final segment $(s,b)$ without residual and with drift bounded by a fixed $M$, use $r-s$ to obtain

$$
 (b-s)Y(b)\le (1+2(b-s)(M+K)^2)\int_a^b Y.
$$

The theorem `Remainder.fast_existence` first chooses a uniform $K$ and a positive upper bound on the scale, constructs strong solutions for all admissible intervals, scales, primitives, drifts and residuals, then gives the terminal bound on every qualifying final segment.

## Physical estimates and assembly

`Remainder/HardyGeometry` through `Hardy` establish a distance-weighted Hardy inequality on the original domain. For a smooth defining function $F$ positive inside, $|\nabla F|^2+F^2$ has a strictly positive lower bound on the closure and $F$ is bounded by a constant times wall distance $r$. Integrate by parts with the flux $|u|^2\nabla F/F$ for compactly supported fields, then extend by graph closure and Fatou's lemma. This yields an $L^2$ scalar $h$ with $rh=|u|$ and $\|h\|_2\le H\|u\|_V$. Uniform bounds on $\sigma|U|$ and $\sigma r|DU|$ suffice for the drift in $L^2$. `ForceBound` converts $\|rR\|_2\le M\sigma$ into a dual estimate.

`Rapid.lean` states pointwise hypotheses on the smooth approximation $U$, continuous residual $R$ and full matrix primitive $P$. For $A$ one needs only $r^2|DU-\sigma^{-1}A|\le Mr^2+\kappa$. `Matrix`, `Symmetrize` and `Strain` construct self-adjoint multipliers on $L^2$ and time derivatives. `StrainResidual` and `StrainWork` cancel transport by zero trace of the test, without imposing tangency on $U$. The loss is at most $\kappa H^2\|u\|_V^2$. Choose $\kappa$ from the domain first so $\kappa H^2\le1/8$. `Realizes` and the graph trilinear form give `Conservative` for physical convection. `PhysicalFast` and `RapidCorrection` connect these estimates to the uniform theorem. Section 12.5 uses $\sigma=\varepsilon$ and $P$ equal to $\varepsilon^2$ times the fast primitive, as in Section 15.

`SmoothSlice`, `Classical`, `Combine` and `CorrectionSolution` use the equation to form the elliptic load with pressure, and the drift supplies both cross-transport terms. `SmallDrive` handles the bounded drift and small error in Section 10. `RapidDrive` handles large drifts in Sections 6 and 12.5. Both yield strong solutions with homogeneous wall data and the same prescribed forcing. In `RapidFamily.lean`, `BuildsLayers` constructs a smooth family satisfying `Rapid` from each admissible slow field. [InnerConstruction](../NavierStokes/Layers/InnerConstruction.lean) and [OuterConstruction](../NavierStokes/Layers/OuterConstruction.lean) supply this property. `ShortDrive.lean` combines it with `slowFlow` for arbitrarily short approximation with all force components.

## Exponential layer integrals

`DecayFlux`, `Envelope` and `LayerNorm` use the zero-trace flux $(1-\exp(-\mu F))\nabla F$. Expanding its divergence gives a uniform bound on $\mu\int\exp(-\mu F)$. Using $F\le Lr$, the pointwise estimate $|R|\le A+B\exp(-cr/\delta)$ yields

$$
 \|R\|_2\le C(A+B\sqrt\delta),\qquad
 \|rR\|_2\le C(A+B\delta\sqrt\delta).
$$

Constants depend only on the domain and $c$. The scale $\delta$ is the physical layer width in Sections 12.5 and 15. These estimates also imply the weaker bounds in Section 6.

## Nonzero normal boundary data

`WallData`, `WallEquation` and `WallMomentum` treat $U+iw$ for a smooth approximation $U$ and zero-trace correction $w$. First put the spatial derivatives of $U$ into the gradient graph. `MixedWork` identifies a single cross-transport term with the trilinear form, canceling wall terms by zero trace of the test field. `FullRate` combines time derivatives and loads in one weak equation. `Evolution.normal` supplies the wall trace, divergence, weak momentum equation and pressure, yielding `NormalControlled`. For approximations satisfying `Rapid` with no final forcing, `rapid_wall` in `RapidWall` preserves the original support of the smooth scalar control and makes the terminal difference arbitrarily small in $V$. [FixedWave](../NavierStokes/BoundaryDirection/FixedWave.lean) and related modules construct the nonzero normal approximation. See [Normal boundary control](Normal.md).
