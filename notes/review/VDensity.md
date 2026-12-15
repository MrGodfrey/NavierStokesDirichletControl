# Density of smooth solenoidal fields in the form norm

For any positive dimension and admissible smooth bounded domain, [VDensity](../../NavierStokes/Spaces/VDensity.lean) identifies the full $H^1$ closure of the jets of compactly supported smooth solenoidal fields with the weak gradient graph of $V$. See [lines 106–114](../../paper/main.tex#L106-L114) and [777–795](../../paper/main.tex#L777-L795). `VGraph_smooth_approx` supplies a strongly convergent sequence and `V_smooth_approx` gives strict error below any positive tolerance.

## Proof

1. `Trace` defines $V=H\cap H^1_0$ using ambient gradient tests for $H$. The initial closure defining $H^1_0$ permits arbitrary smooth interior fields. `Domain.mem_VGraph_iff` identifies all distributional derivatives. The norm contains the value and each derivative.
2. `VParts` extends integration by parts from smooth interior fields to the zero-trace graph. Matrix tests may have nonzero wall values. Multiplying by the scalar kernel differentiates both the matrix and the field.
3. In `VInverse` the deformation derivative $B$ is uniformly close to the identity. Put $A_{ij}=(B^{-1})_{ij}B$. The sign from the kernel derivative cancels the integration by parts sign. The input for derivative $j$ in `VPush` is
   $$
   \sum_i\left(A_{ij}\partial_i u+(\partial_i A_{ij})u\right).
   $$
   Integration in the original variable already implements the pushforward. No second Jacobian is needed.
4. `VInput` uses compactness to get uniform convergence $A_{ij}\to\delta_{ij}I$, $\nabla A_{ij}\to0$. The derivative input converges strongly in $L^2$. `VSequence` chooses displacements and kernel radii at most $1/(n+1)$ with common interior support constraints. A Schur bound $\sqrt{8^d}$ extends weak convergence to strongly varying inputs.
5. `VApproximation` identifies the jet of each single ambient smooth, compactly supported, divergence-free field. This explicit sequence converges weakly in the graph. `closure_smoothSolenoidalJets_eq_VGraph` uses double orthogonality to deduce norm density, then selects a new strongly convergent sequence.

## Verification scope

Cached builds of `NavierStokes.Spaces.VDensity` and `NavierStokes.Equations.InteriorImplication` succeeded. The 45 named declarations below plus `Domain.dense_graph_tests` and `Targets.InteriorTracking.density` used only `propext`, `Classical.choice` and `Quot.sound`. The latter theorem takes only Theorem 1.3 as premise and concludes 1.4. Proving 1.3 was outside this review. The reviewed `Equations/InteriorImplication.lean` had SHA-256 `f5ba233b68d8949bc8b4375f5eaf9c15857355c61c48461ce942ca1272bf80a8`.

| Spaces module | SHA-256 | Declarations |
|---|---|---:|
| VParts.lean | `faf1a3b44e0c3c73ad70ac616cb5e550f28c4667b871cc8297881476c5dd619f` | 8 |
| VInverse.lean | `5f68b14f83022de53a7e25c946e76d6864b2b7e9abc1d68d6eeea7a6dd897fdb` | 13 |
| VInput.lean | `54069a510171b017e2b59a3af9ce5498c96069ddab43c5db16c0aee85378d12a` | 7 |
| VPush.lean | `571625b654f11c881bd0532d9e5fd65a4036685280bac7d653764557ce954714` | 2 |
| VSequence.lean | `b68a1c34f6ebd0a868d4482ad0e7fe249a56d2b370e6a156a16ce8ceab8414fe` | 6 |
| VApproximation.lean | `9a2f598af6119bbfc25cb636539e1f85abff853d5a4d8c0daadf52ac18a5e88f` | 6 |
| VDensity.lean | `1587d10d027853ff466260f973d7e2896c1eb22512bf2dc02687da88a7c606b9` | 3 |
