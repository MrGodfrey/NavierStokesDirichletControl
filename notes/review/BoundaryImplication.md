# From normal boundary tracking to terminal density

[BoundaryImplication.lean](../../NavierStokes/Equations/BoundaryImplication.lean) proves the implication from Theorem 1.1 to Theorem 1.2, including the exact terminal trace. The historical review compared [the paper](../../paper/main.tex), lines 206–217 and 2020–2099, with `d74d00bc8dfb1925ce622e8c5c89b0a7f486b16d` and the additional modules below. A single-threaded check imported 20 modules. The 128 public declarations used only the three standard Lean axioms.

```lean
example : Targets.BoundaryTracking → Targets.BoundaryDensity :=
  Targets.BoundaryTracking.density
```

| Module | Git blob |
|---|---|
| Equations/BoundaryImplication | `050bb6265af1ab42ac57d76f84f04c5a341f404c` |
| Control/RampSolution | `3ef5388385b85109679361caa42d1f486a84c33c` |
| Control/RampEquation | `c4e9c845107b91b83bb4fff5080370480eec0641` |
| Control/RampEnergy | `df327f57bdfbed1c18f157938e467d3dff5cbbd7` |
| Control/RampWork | `a3caa922f2e5a9a3700ef66fad6a546fccab451a` |
| Control/RampLoad | `35ac98a5302f8b4b7725d26cf741767fd33e9f4b` |
| Control/DriftWork | `c31f82ceb17f794efb51e35213b7dd05a65d95ef` |

## One correction over both intervals

For $w\in V$, $y\in V_{\Gamma,n}$ and $\lambda=\min(t/h,1)$ take $A=(1-\lambda)w+\lambda y$. Write $b(a,c,v)=\int(a\cdot\nabla)c\cdot v$ and $Q(a,c)(v)=-b(a,v,c)$. For solenoidal $a$ and $v\in V$, the zero trace of $v$ gives $Q(a,c)(v)=b(a,c,v)$ even with nonzero normal flux of $a$. The correction load is
$$
F(t,z)(v)=-(\nabla A,\nabla v)-Q(A,A)(v)-(\dot A,v)-Q(A,z)(v)-Q(z,A)(v).
$$
Moving this load to the left gives all four convection terms and the time derivative of $U+A$. For fixed $h>0$ the drift is continuous and the prescribed load belongs to $L^2_tV'$. The same convergent Galerkin subsequence identifies the load and transmits energy inequalities from zero and almost every starting time. The graph representative $z$ satisfies $Jz=U$ almost everywhere. Continuity of $A$ at $h$ cancels the endpoint terms, even when the holding interval has length zero. Pressure recovery, the scalar trace lifting, Green's formula and trace uniqueness supply the distributional pressure, trace regularity, zero flux and support.

## Uniform tolerance and endpoint

Let $M=\sup_t\|U(t)\|_2^2$ and $Q_t=\int_0^t\|z\|_V^2$. The graph norm includes mass. A drift estimate with coefficient $1/16$ followed by Young's inequality leaves $3Q_t/2$ before estimating the stationary residual. The ramp costs at most $2p\sqrt M$ in derivative work, with $p=\|P_{\overline V}(w-y)\|_2$. Take $C_0=1$, $C=2$, $J=\max(1,\beta)$ and $K=\max(1,\alpha,R)$ in `RawEnergy`, where only the ramp bounds $\alpha,R$ depend on $w$.

Approximate $q=\Delta y-(y\cdot\nabla)y$ by a load $f$ with error at most $\xi$ in $V'$. Then $4|q(z)|\le\|z\|_V^2+4\xi^2+4\|f\|_2\sqrt M$. Absorption for integrated drift coefficient at most $1/4$ yields
$$
Q_{h+s}/s\le(2C+16)(\rho^2/s+\xi^2+s\|f\|_2^2).
$$
Choose $\xi,f,s,\rho$ before $w,K,h$. The stationary interval gives a time in $(h+s/2,h+s)$ with strong continuity and a strict full $H^1$ estimate for the zero-trace error. This avoids restarting at $h$. Set the duration of the initial approach to rest last. The result uses only incoming $V$ data and normal targets, a restricted case of the paper's switching lemma. Density inferred from tracking here cannot serve as a premise for tracking itself.
