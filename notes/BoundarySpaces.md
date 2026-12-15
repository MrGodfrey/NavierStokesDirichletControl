# Two trace spaces and nonzero data on every control patch

[TraceSpace](../NavierStokes/Examples/TraceSpace.lean) and [LocalTrace](../NavierStokes/Examples/LocalTrace.lean) test the general initial-data clause in Theorem 1.1 and the exact terminal trace in Theorem 1.2 against manuscript lines 102–148. The first reformulates weak normal traces and time integrability. The second supplies data that require nonzero controls. None of the four proofs depends on these examples.

## Hilbert realization of the trace space

Let $X=H^1(D;\mathbb R)$ with its full norm. Lean represents $X$ by the closed graph of the scalar field and its weak derivatives. The [trace operator](../NavierStokes/Spaces/TraceMap.lean) $T:X\to L^2(\partial D)$ has kernel $H^1_0(D)$ by [h10_iff_zero_trace](../NavierStokes/Stokes/PressureDensity.lean). On a smooth boundary use the quotient norm

$$
 H^{1/2}(\partial D)=T(X),\qquad
 \|g\|=\inf_{Tz=g}\|z\|_X.
$$

This avoids choosing chartwise fractional norms. Put $K=\ker T$ and identify $X/K$ with $K^\perp$. Write $P$ for the orthogonal projection onto $K^\perp$. Lean's `Half`, `onWall` and `halfTrace` denote $K^\perp$, $T|_{K^\perp}$ and $P$, respectively.

- `onWall_injective` and `onWall_halfTrace` give injectivity of the restriction and $TP=T$. For each trace in $T(X)$, `minimum_extension` proves minimality of the representative's norm among all lifts.
- `timeTraceHalf_iff` identifies the time-dependent lift definition with $L^2(0,T;K^\perp)$. One direction projects a time-dependent field satisfying the weak gradient relation almost everywhere by a bounded linear map. The converse uses the minimum-norm lift. Both preserve the original boundary class without making potentially nonmeasurable pointwise choices.
- For $u\in L^2(D)^d$ with $\operatorname{div}u=0$, define the $H^{-1/2}$ functional by

  $$
  \langle\gamma_n u,Pz\rangle=\int_D\nabla z\cdot u.
  $$

  Density of compactly supported smooth functions in $K$ makes the pairing independent of the lift, as proved in `zero_pair` and `normalDual_pair`. From [hBySobolev](../NavierStokes/Examples/DomainAudit.lean), `hByNormal` characterizes $H(D)$ by vanishing divergence and $\gamma_n u=0$, without requiring $u\in H^1$.
- If $u$ admits an ordinary trace, `normalDual_classical` identifies the functional on every $K^\perp$ test with the normal component of that trace. The Hausdorff measure convention introduces the fixed positive [surfaceScale](../NavierStokes/Spaces/AreaSurface.lean). Writing $D.\mathrm{surface}=c\,dS$, the Lean surface integral is $c$ times the weak normal pairing. Using $dS$ recovers the usual formula. Zero total flux, almost-everywhere equality and equality of traces are invariant under this scaling.

## Strict inclusion on arbitrarily small relatively open patches

Let $\Gamma=\partial D\cap U$ be nonempty and relatively open. Choose $a\in\Gamma$, $n_i(a)\ne0$ and $j\ne i$, using $d\ge2$. Take a smooth cutoff $\chi$ compactly supported in $U$ and equal to one near $a$. For $\phi(x)=\chi(x)x_j$ put

$$
 w=(\partial_j\phi)e_i-(\partial_i\phi)e_j.
$$

Commuting mixed derivatives gives zero divergence. The field vanishes outside $U$ and equals $e_i$ at $a$. Its normal component is nonzero on a nonempty relatively open patch of positive surface area. Thus $w|_D\in V_\Gamma\setminus H$. Subtracting a [tangential lift](../NavierStokes/Spaces/TangentDensity.lean) produces

$$
 y\in V_{\Gamma,n}\setminus H,\qquad \gamma y=c n,\qquad
 c\ne0,\qquad c=0\text{ off the patch},\qquad\int_{\partial D}c=0.
$$

Consequently `strict_closure` gives $H\subsetneq L^2_\gamma$ on every admissible domain and patch. For any $0<\tau<T$, `any_patch` starts at $-y$ and applies Theorem 1.1 to track any prescribed free trajectory and Theorem 1.2 to approach $y$ with arbitrary accuracy and exact trace $cn$. Closedness of $H$ and strong initial continuity keep the velocity outside $H$ on a positive initial interval, so both controls are nonzero almost everywhere there. No regularity of the patch edge is required. The terminal trace is the spatial trace of $u(T)$. The time equivalence class of the control needs no specified value at $T$.

After building, run `lake env lean -j1 -DautoImplicit=false tools/Statements.lean`. The trace test starts with nonzero weak normal trace and obtains a square-integrable control in the trace Hilbert space and pointwise agreement on the closed tail. It checks that the boundary and half-order trace classes are nonzero almost everywhere initially, and separately verifies the pairing with Euclidean surface measure.
