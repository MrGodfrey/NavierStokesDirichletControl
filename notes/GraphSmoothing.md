# Modified energy via orthogonal projection onto a gradient graph

> This note records the early finite-dimensional and full-space smoothing arguments. The main theorems use the full-space construction in [Remainder](Remainder.md) and a separate [frequency response estimate](Harmonic.md) for the compact modes in three dimensions.

Compare manuscript lines 1486–1548, 3430–3445 and 3649–3672 with `NavierStokes/Energy/Smoothing.lean` and `SmoothingDeriv.lean` in namespace `NavierStokes.Energy`.

## Galerkin spaces

Let $H=L^2(G)^d$, $F=L^2(G)^{d\times d}$ and let $V_m\subset V(G)$ be a fixed finite-dimensional subspace viewed inside $H$. Write $D:V_m\to F$ for the weak gradient. For fixed $\delta>0$ use the Hilbert direct sum to define

$$
 M=\{(u,\delta Du):u\in V_m\},\qquad S f=\operatorname{pr}_1\Pi_M(f,0).
$$

Finite dimensionality gives completeness by `scaledGraph_complete`. Set `letI := scaledGraph_complete D δ` and take `scaledGraph D δ` for `M` in the subsequent lemmas. Since $H$ includes all square-integrable vector fields, matrix multiplication need not preserve zero divergence.

Contractivity of the projection gives $\|Sf\|\le\|f\|$ and $\delta\|DSf\|\le\|f\|$. Compare the projection distance from $(w,0)$ with the distance to $(w,\delta Dw)$ to get $\|w-Sw\|\le\delta\|Dw\|$ for $w\in V_m$, precisely the scope of `graph_cut`. Pairing the embeddings $x\mapsto(x,0)$ on both sides proves self-adjointness of $S$. The constants are independent of $m$. In general $S^2=S$ need not hold.

Let $B(t)=P(t,\omega t)$, where $P$ multiplies by a symmetric matrix primitive. Evaluate $A=\partial_\theta P$ and $R=\partial_tP$ at $(t,\omega t)$. With $P$ differentiable in operator norm, `hasDerivAt_fastPhase` gives $B'=R+\omega A$. Put $v=Sw$, $c=\tau\delta$ and

$$
 E=\tfrac12\|w\|^2+c\langle Bv,v\rangle,\qquad h=2cS(Bv).
$$

For $|c|\|B\|\le1/4$, `modifiedEnergy_bounds` yields $\|w\|^2/4\le E\le3\|w\|^2/4$. Combining `correctionTest_bounds` with `mem_scaledGraph_iff` gives $h\in V_m$, $\|h\|\le2\tau\delta\|B\|\|w\|$ and $\|Dh\|\le2\tau\|B\|\|w\|$. Thus $h$ is solenoidal with zero trace and is an admissible test in the same finite-dimensional equation.

| Manuscript lines | $\tau$ | $\omega$ | $c$ | Identity |
| --- | --- | --- | --- | --- |
| 1501–1535 | $1$ | $\delta^{-2}$ | $\delta$ | `phase_scale_sq` |
| 3430–3445 with $\delta=\varepsilon$ | $\delta^2$ | $\delta^{-4}$ | $\delta^3$ | `phase_scale_fourth` |

Both cases give $c\omega=\delta^{-1}$. Since $M$ and $S$ are fixed in time, `hasDerivAt_modifiedEnergy` gives

$$
 E'=\langle w',w+h\rangle+\delta^{-1}\langle Av,v\rangle+c\langle Rv,v\rangle.
$$

Test separately with $w$ and $h$. The first equation contains $\delta^{-1}\langle Aw,w\rangle$ on the left. The second controls all transport terms. By `modifiedEnergy_cancellation` the absolute difference between $E'$ and $\langle w',w+h\rangle+\delta^{-1}\langle Aw,w\rangle$ is bounded by

$$
 2\|A\|\,\|Dw\|\,\|w\|+|c|\|R\|\,\|w\|^2,
$$

with no singular coefficient $\delta^{-1}$.

## Full test space and scope

Lines 3654–3668 test against every $\phi\in V(G)$, requiring the gradient graph of all of $V(G)$ at scale $\lambda$. Completeness follows from closedness of $V(G)$ in $H^1$ and equivalence of the graph and $H^1$ norms at fixed $\lambda>0$. For $q=-\lambda^2Sf$, `compact_corrector_bounds` gives $\|q\|\le\lambda^2\|f\|$ and $\|Dq\|\le\lambda\|f\|$. The estimate `abs_inner_sub_smoothing_le` gives $|\langle g-Sg,\phi\rangle|\le\lambda\|g\|\|D\phi\|$. The finite-dimensional graph alone cannot justify this last estimate on the full space.

This smoothing step avoids the Stokes spectral decomposition, finite rank below a spectral threshold and inclusion of all low modes in the Galerkin space. The later test by $\mathcal A_{\rm St}w$ still needs justification and can retain the original Stokes modes. These abstract estimates alone do not construct Sobolev spaces, differentiable multiplication operators or Galerkin solutions, or prove the transport estimates, boundary-layer bounds or limiting argument.
