# Linearization about a smooth background and higher-order weighted estimates

## Operators

Let $i$ embed the graph space $V$ of solenoidal $H^1$ fields with zero trace into the full velocity space $H=L^2$. The $V$ inner product includes the mass term. For a smooth background $B$, `Linear/Columns`, `Drifts` and `Adjoint` define two right-hand sides.

- The forward operator is $iy-\operatorname{div}(B\otimes y+y\otimes B)$.
- The backward operator is $iy+(\nabla y+\nabla y^T)B$. Its pairing with the forward equation also reverses time.

The test velocity has zero trace, so integrating the divergence by parts imposes no further boundary condition. The background may have nonzero divergence. `Linear/Physical` identifies the forward operator with the linearization of convection when the background is the reference velocity. `Linear/Response` and `Invertible` turn the Volterra fixed point into a boundedly invertible operator on the full space of Stokes data. `Linear/Family`, `Rescale` and `Temporal` rescale time and use smooth dependence of the inverse to obtain time derivatives of all orders in the open interval. Spatial regularity in `Linear/Symmetric`, `Regular` and `Classical` yields the pointwise backward equation on the closed domain, zero wall values, normalized pressure and a representative agreeing at every time.

## Weighted estimates

The time estimates are in `Linear/WeightedAlgebra`, `WeightedSpeed`, `WeightedFactors`, `WeightedTest`, `WeightedInterval` and `WeightedEstimate`. The spatial estimates are in `Linear/WeightedRepresent`, `WeightedDrift`, `WeightedJets`, `WeightedLoad` and `WeightedSpace`. The theorem `Linear.Background.weighted` proves `WeightedGoal` uniformly over backward subintervals of a fixed background interval.

Write $C$ for the mass-corrected backward operator, $w$ for the abstract solution and $v=w'$. Set $U=\|iw\|^2$, $W=\|w\|^2$, $D=\|iv\|^2$, each in the corresponding space. The analogous quantities for $(v,v')$ are $U_1=D,W_1,D_1$.

In the interior, $i^*(Cw-iv)=w$ and differentiation gives $i^*(C'w+Cv-iv')=v$. Choose $K\ge1$ to bound the squared norms of the two loads by $KW$ and $K(W_1+W)$. For either pair let $E$ be the lower-order error, zero for the first pair and $W$ for the second. Testing with the solution and its derivative yields

$$
 W'+D\le K(W+E),\qquad W^2\le2KU(W+D+E).
$$

If a nonnegative weight $P$ satisfies $(|P'|+(K+1)P)^2\le PR$, completing the square gives

$$
 (PW)'+\tfrac12P(W+D)\le(K+1)PE+KRU.
$$

Set $r=q(\kappa(l^4+l^8),l,t)$ and $\theta=\exp(-2A(L,r,0))$. To avoid assuming higher regularity at either endpoint, choose $0<a<l$ and on $a\le t<l$ put $p=1-a/t$, $P_0=p^2\theta\sqrt r$ and $P_1=p^4\theta/r^2$. The bounds $r\ge\kappa$ and $|r'|^2\le16\kappa^{-1/2}r^{5/2}$ allow $R_0=\delta\theta r^3$, $R_1=\delta P_0$ and $P_1\le\delta P_0$. Add the two estimates and absorb the lower-order term. For $[s,b]\subset(0,l)$ take $a=s/2$ and integrate from $a$ to $b$. The weight vanishes at $a$ and $p\ge1/2$ on $[s,b]$. Uniform bounds on compact subintervals, `Heat.open_estimate` and functions vanishing at the endpoints give integrability and the estimate on the full interval.

Finally use the stationary load $f=Cw-iw-iv$ and its derivative. The $L^2$ bounds first control the velocity in $H^2$ and pressure in $H^1$, including time derivatives. Product estimates with smooth coefficients then bound $f$ in $H^1$ and $H^2$, successively yielding velocity and pressure in $H^3$. The linear estimates assume a smooth background. Section 7 allows the zero background for null control, and Section 14 uses an extension from the closed cylinder. The extra remark on discontinuous coefficients lies outside the four main statements.

## Uniformity and applications

In dimension two or three, fix a domain, a globally smooth background and the outer time interval. Given any positive tolerance and a parameter at least eight, choose a threshold uniform in the initial graph-space datum and all subintervals of length in $(0,1]$. One weight controls velocity in $H^3$, pressure in $H^3$, the velocity time derivative in $H^2$ and the pressure time derivative in $H^1$. The proof establishes integrability explicitly. The representatives agree with the pressure-normalized classical fields at every interior time, with spatial identities for time derivatives holding almost everywhere. The heat estimates in `Observability` and the elimination of local pressure then yield null control. See [Observability and support](review/Observation.md).
