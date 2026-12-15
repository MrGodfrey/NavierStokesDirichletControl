# Semantic review of the first target definitions

This is a source review of `c36894f0d095a82b3bb6c9fe5a8201330343b57f` against [manuscript lines 1–270](../../paper/main.tex#L1-L270). These draft files were read without compilation. At this stage only the target propositions were in scope. Trace theory, pressure recovery and the main proofs required further work. See the later [definition audit](DefinitionAudit.md).

| File at the draft commit | Git blob prefix |
| --- | --- |
| `Spaces/Domain.lean` | `7d00da1b77` |
| `Spaces/Sobolev.lean` | `cf641dd6f2` |
| `Spaces/Trace.lean` | `a7d2e237c4` |
| `Equations/Weak.lean` | `c034012e11` |
| `Equations/Targets.lean` | `e7709a64c4` |

## Match to the statements

The quantifiers, control support, approximation norms and pointwise-in-time agreement match the four theorem environments. The drafts contain no hypothesis of global strong regularity in dimension three.

| Manuscript lines | Draft location | Finding |
| --- | --- | --- |
| 71–105, 226–244 | Domain 32–54, 83–89 and Weak 28–68 | Smooth bounded connected domains in dimensions two and three. A relatively open patch can meet only one component. Any nonempty open interior region is admissible. Viscosity is one. |
| 107–144 | Sobolev 34–83, Trace 30–120 and Weak 72–142 | The larger closure defines the initial space. Off-patch vanishing gives a single total flux constraint. Strong initial attainment is an output property stated at lines 143–144. |
| 146–168 | Weak 82–112 and Targets 60–68 | The given free trajectory needs no initial agreement with the controlled state. Both branches of 1.1 require equality on the closed tail. Each subpatch permits a new witness for $H$ data. |
| 203–217 | Targets 42–45, 72–75 | For 1.2 the same trajectory gives terminal strong continuity, strict $L^2$ accuracy and, for a normal $H^1$ target, strict full $H^1$ accuracy with difference in $V$. |
| 246–266 | Targets 23–24, 48–52, 79–91 | A fixed unit direction precedes the control region. The real scalar is smoothly extended by zero with compact support before $\tau$ or $T$. The Leray–Hopf path tracks at every specified time in 1.3. The same witnesses give both strict errors for $V$ targets in 1.4. |

The statements outside the theorem environments at lines 170–201, 219–222 and 268 onward include oblique control, controlled references, additional strong regularity and vector boundary control. Any future treatment of the controlled reference must check whether the stronger initial continuity condition is allowed on the input.

## Geometry and function spaces

A regular defining function with negative interior gives the outward normal by normalizing its gradient. Only the boundary values constrain `D.normal`. A smooth extension $N$ can be constructed with local charts and a partition of unity. Mathlib's diameter normalization for Hausdorff measure requires the factor $\omega_k/2^k$, equal to one on curves and $\pi/4$ on surfaces. The sup-norm identity `hausdorffMeasure_pi_real` cannot be applied directly to a Euclidean plane. A common positive normalization across components is needed for total flux. Equality of null sets alone is insufficient.

`wallSupport` closes the nonzero set on the wall, a closed subset of the compact ambient support. Smooth data can be extended transversely and cut off. Confining the entire smooth extension to the wall would force zero control.

`HasGrad` tests distributional differentiation only in the open domain. Local integrability and injectivity prevent the fallback in `Distribution.ofFun`. The test order is infinite. `H10` uses closure in the full jet norm $\|u\|_2^2+\sum_i\|g_i\|_2^2$ under a square root. A bare subtype of velocity inherits the $L^2$ topology, so arguments for $V$ continuity need `gradientGraph` or explicit jets. `TimeH1` includes both time integrability conditions.

Ambient gradients in $H$ encode zero divergence after extension by zero. Green pairing defines the normal functional on $H^1/H^1_0$. Its identification needs ambient smooth density. `HasTrace` closes the graph of smooth restriction. Required properties include bounded linearity, existence, uniqueness and kernel $H^1_0$. The quotient realization of `TimeTraceHalf` permits a minimal-norm lift orthogonal to this kernel. For a normal control, $u\cdot N$ supplies a scalar lift. The same witness $g n$ yields almost-everywhere membership in the normal subspace. `WeakOn` tests against all ambient velocities.

## Momentum and energy

A common distribution $p$ acts on scalar tests in every coordinate by
$$
\iint(-u_i\phi_t-\sum_j u_i u_j\partial_j\phi-u_i\Delta_x\phi-f_i\phi)=\langle p,\partial_i\phi\rangle .
$$
The pressure sign and spatial Laplacian agree with the PDE. Each integral has its own integrability condition. Time measurability follows through linear and bilinear pairings, since arbitrary time-slice representatives need not be jointly measurable. `LerayHopf` records the energy inequality from the initial time and almost every later start to every subsequent time. It includes weak continuity, initial attainment, $L^\infty_tH$ and $L^2_tV$ control and integrable work. The inhomogeneous boundary problem has a different energy class.

To transfer free solutions defined by solenoidal tests, subtract $\theta(x)\int\phi(t,y)\,dy$ for a fixed unit-mass test $\theta$. Local divergence inverses and transfer of masses between overlapping supports give a lift continuous on each compact support. Two lifts differ by a solenoidal test. Applying the residual recovers pressure with the required sign. See [Pressure](Pressure.md).

## Proposed checks at the draft stage

- Changing only the terminal value of the zero solution preserves its interior distributions but violates weak continuity. A nonzero constant field in the unit ball is divergence-free yet fails the ambient gradient test. Two normalized bumps on disjoint subpatches give nonzero zero-flux data by subtraction.
- On $1<r<2$, take $\Phi=\log r$ in dimension two or $-1/r$ in dimension three. Then $u=\alpha\nabla\Phi$ and $p=-\alpha'\Phi-\alpha^2|\nabla\Phi|^2/2$ solve the unforced equation. The normal values $-\alpha$ and $2^{1-d}\alpha$ give opposite nonzero fluxes. A time bump tests the distinction from homogeneous energy inequalities.
- In an interior cylinder aligned with $e$, write $m=d-1$, $q=|z|^2$. For a smooth bump $\psi(t,q,s)$ away from the axis, set $A=\psi_s$, $B=-m\psi-2q\psi_q$ and $u=(zA,B)$. Then $mA+2qA_q+B_s=0$. The velocity residual has the form $(zR,C)$ with
  $$
  \begin{aligned}
  R&=A_t+A^2+2qAA_q+BA_s-2(m+2)A_q-4qA_{qq}-A_{ss},\\
  C&=B_t+2qAB_q+BB_s-2mB_q-4qB_{qq}-B_{ss}.
  \end{aligned}
  $$
  Taking $p=\frac12\int_q^{q_1}R(t,Q,s)\,dQ$ gives force $e(C+p_s)$. The whole solid cylinder must fit in the control set because pressure may reach the axis. The energy identity forces a nonzero control for a nonzero bump. This is a test case, with no assertion of controllability for arbitrary data.
