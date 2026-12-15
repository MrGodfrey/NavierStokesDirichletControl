# Strong density in the solenoidal velocity space

For any positive dimension and any smooth bounded domain in the project, [HDensity](../../NavierStokes/Spaces/HDensity.lean) proves
$$
\overline{C^\infty_{c,\mathrm{div}}(D)}^{L^2}
=\overline V^{L^2}=H.
$$
The inclusion $V\subseteq V_{\Gamma,n}\subseteq V_\Gamma$ then gives $H\subseteq L^2_\gamma$ for every set $\Gamma$. These are the $H$ assertions of [the paper](../../paper/main.tex), lines 106–127 and 785–788. No assumption of simple connectedness, PDE existence or control is required. Orthogonality to ambient gradients encodes the weak zero normal trace.

## Argument

1. `H_ambient_fderiv` multiplies a smooth scalar by a cutoff equal to one near the closed domain. This preserves the gradient there, so the orthogonality applies to the kernel.
2. `smoothPush` integrates the kernel against $D\Phi(x)u(x)$ in the original variable. This is smoothing after pushing forward a vector measure. An additional inverse Jacobian here would count the change of variables twice. Differentiation in $x$ contributes the sign and $D\Phi$ needed to cancel divergence. Signed integrable weights are handled by differences of finite positive measures.
3. `smoothSolenoidal` requires a globally smooth, pointwise divergence-free field with compact support inside the domain. Integration by parts gives ambient gradient orthogonality. The same field supplies the weak gradient and the witness for $H^1_0$.
4. `schur_column_inside` gives unit column mass only when the shifted kernel support lies inside the domain. Uniform continuity treats continuous tests. Continuous approximation and the Schur norm bound $\sqrt{8^d}$ treat $L^2$ tests. `smoothSolenoidal_test_exists` chooses the displacement, near-identity derivative and smoothing radius together.
5. The construction approximates one pairing at a time. If an orthogonal vector paired nontrivially with an element of $H$, choose the absolute value of that pairing as the strict tolerance. This contradicts orthogonality to the smooth fields. The double orthogonal complement then gives norm density.

These modules alone establish neither density in the $H^1$ norm of $V$ nor the equality of the two admissible boundary closures. The weak normal trace operator and total flux identity require separate arguments.

## Reproduction evidence

The command `LEAN_NUM_THREADS=1 lake build NavierStokes.Spaces.HDensity` recompiled the four modules below. Their source hashes stayed unchanged and `#print axioms` on 35 public names returned only `propext`, `Classical.choice` and `Quot.sound`. The check reused external dependencies.

| File under `NavierStokes/Spaces` | SHA-256 | Public declarations |
|---|---|---:|
| HKernel.lean | `44929d4de4733d6cab570ddebe6171334d8ace68790443aa540cef7d4d84b782` | 14 |
| HField.lean | `14d89f75f8e6bc29a072b462d0c09386bcafa1e7a9b55a5c429af934bdd5b710` | 5 |
| HPairing.lean | `ed72a91cde67f8a815105eb1e139be896c13efdf2e4049c9f63e49981cc7db65` | 6 |
| HDensity.lean | `a0a5760d4eb175b32880dca9dff6a62793ea2c5de1a15dd202c5ee9225497bde` | 10 |
