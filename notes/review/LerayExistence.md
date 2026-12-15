# Galerkin convergence and Leray–Hopf existence

The review used `Energy/{PhysicalInitial,PhysicalCompactness,PhysicalLimitEnergy}` and `Pressure/{TestPathLoad,TestPathMomentum,TestPathLeray}` at `267c182c92d88b3827e2c94a83a2fa3d11a85cc6` together with the six modules below. A single-threaded check of all 12 modules found only `propext`, `Classical.choice` and `Quot.sound` among 73 public declarations. The following independent instance uses the original $H$ initial space.

```lean
example {d : ℕ} (D : Domain d) (hd : d = 2 ∨ d = 3) {a b : ℝ} (hab : a < b)
    {x : D.Velocity} (hx : x ∈ D.H) (f : Force d) (hf : Continuous f) :
    ∃ u, D.LerayHopf x f u a b := D.exists_lerayHopf hd hab hx hf
```

| Module | Git blob |
|---|---|
| Energy/GraphTestProjection | `d6eb536d0234e0fb17234444606019e7373fdb58` |
| Energy/GraphTestStage | `58ff0e85b165cf6b70438381ae37cf1cfa8dbd2e` |
| Energy/GraphTestLimit | `66ad813cdcd3e6b17ac6e9ba5a1acb332cd87ef0` |
| Energy/GraphTestEquation | `ec2f37793c36818dee81418788471e8218588e34` |
| Energy/GraphTestPhysical | `495cee3a06fed2d4d681f0d9365e1c875bd87c80` |
| Equations/Existence | `50b613d0a03f8d5fde7b7fd3bd83724336a329a6` |

## Passing the equation to the limit

The spectral projections for the mass and graph inner products agree on the form space. Subtracting the two orthogonality identities handles the gradient pairing. The time product rule for the absolutely continuous pairing with an endpoint-zero test gives
$$
(\phi',u)-(\nabla\phi,\nabla u)-b(u,u,P_n\phi)+F(P_n\phi).
$$
The mass and viscous terms already lose the projection at finite dimension. Weak graph convergence treats the linear terms. With zero boundary trace the convection flux converges strongly in $L^1_tV'$ by strong $L^2_tL^4_x$ convergence. Pair it with uniformly bounded tests converging pointwise in the graph norm. Variable loads also require strong $L^2_tV'$ convergence. This flux argument needs a separate check for projected tests at a boundary with nonzero normal trace.

After reversing the sign, the limit has negative test-time derivative, positive viscosity and convection, and negative forcing. Compactly supported solenoidal tests yield smooth graph paths. The pressure equivalence restores a single distribution on the cylinder. Continuity of the force on the compact closed cylinder bounds its dual load and physical work.

## Energy and endpoint values

The projected initial values converge strongly in $L^2$. Pairings against each fixed test converge uniformly in time. Weak terminal convergence, lower semicontinuity of dissipation and convergence of work yield the initial energy inequality. Strong convergence in time gives a further subsequence converging strongly at almost every starting time. For each such start the same subsequence works for every later endpoint.

The energy inequality, vanishing initial work integral and weak continuity give strong initial continuity. Almost-everywhere $V$ membership and weak continuity put the path in $H$ at every time. Uniform boundedness and strong measurability give essential boundedness in time. All properties refer to one path.

The [density identity](HDensity.md) $\overline V=H$ covers all admissible initial data. The result assumes $a<b$, dimension two or three, unit viscosity and continuous space-time force. It covers zero and smooth compactly supported forces. It makes no claim of uniqueness, strong regularity, control or representation of arbitrary dual loads by continuous forces. Together with the recovery lemma, this supplies `initialH1Recovery` independently of Theorem 1.3.
