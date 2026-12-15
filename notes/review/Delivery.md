# Review of the four delivered proofs

The statements and proof dependencies at `b12744f2f3afbd0ad351ea48cd61deabd23e461e` passed review on 14 December 2026. The paper, toolchain, dependency lock and 1,496 non-example modules matched the [previous semantic review](DefinitionAudit.md). The [paper](../../paper/main.tex), lines 69–168, 206–217 and 224–266, permits arbitrary smooth bounded connected domains in two and three dimensions. The definitions retain distributional momentum, weak divergence and traces, strong attainment of initial data and the Leray–Hopf energy inequality where required. They add no three-dimensional uniqueness, global regularity or patch-edge assumption.

| Theorem | Checked scope | Project theorem bodies |
|---|---|---:|
| 1.1 `boundaryTracking` | All $L^2_\gamma$ data, pure normal control, zero force and total flux. For $H$ data, smooth compact support in any prescribed $(0,\tau)\times\Gamma_0$. | 11298 |
| 1.2 `boundaryDensity` | All $L^2_\gamma$ data and targets, strong terminal continuity and strict $L^2$ error at prescribed $T>0$. For $V_{\Gamma,n}$ targets, error in $V$, strict $H^1$ error and exact trace. | 11460 |
| 1.3 `interiorTracking` | Any fixed unit direction, nonempty open control set and $H$ datum. One smooth real control compactly supported in $(0,\tau)\times\omega$. Both tracking results preserve every time of $[\tau,T]$. | 11071 |
| 1.4 `interiorDensity` | The same direction and control set with support inside $(0,T)\times\omega$. Strict $L^2$ approximation for all $H$ data and targets and strict $H^1$ approximation for $V$ targets on the same path. | 8240 |

[Statements](../../tools/Statements.lean) passed using only the root import. Eight example groups cover nonzero traces, subpatches, rotating fields, pressure, free solutions and trace duality. The pressure-free formulation retains the initial and almost-everywhere restart energy inequalities.

Traversal of existing private proof terms reproduced the earlier counts. Only 1.2 calls another main result, 1.1. No example dependencies, missing bodies, project axioms, unsafe or partial definitions were found. The only axioms were `propext`, `Classical.choice` and `Quot.sound`. The [build record](../../state/acceptance.md) documents the separate clean rebuild.
