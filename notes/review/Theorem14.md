# Theorem 1.4 — density under scalar interior control

At `98e3b81f24ec67ba0baf8a4a52adcb0bc7f9789d`, [interiorDensity](../../NavierStokes/Theorems/InteriorDensity.lean#L25-L51) establishes [lines 257–266](../../paper/main.tex#L257-L266) independently of Theorem 1.3. The manuscript matched baseline `9233273`.

## Quantifiers and norms

For every smooth bounded connected domain in dimension two or three, first prescribe a unit direction $e$, then any nonempty open control region $\omega$ in the domain. For arbitrary $T,\eta>0$ and $x,y\in H$, a smooth real control with compact support in $(0,T)\times\omega$ gives force $\zeta e$ and a Leray–Hopf path with $\|u(T)-y\|_2<\eta$. For $y\in V$ the same witnesses give $\|u(T)-y\|_{H^1}<\eta$.

`Spaces/Trace` encodes $H$ through ambient gradient tests and $V$ by adding zero trace. `Spaces/HDensity` proves $\overline V^{L^2}=H$. `SmallH1` includes the value and all weak derivatives. `Equations/Weak` requires weak continuity, strong initial attainment, $L^\infty_tH$ and $L^2_tV$ bounds, distributional pressure, integrable work and the energy inequality from zero and almost every later starting time. The theorem does not assert the additional strong regularity in the following remarks.

## Construction

1. `Layers/InnerDrives` supplies short vector steering, and `StokesH2.physical_exists` realizes the physical nonlinearity.
2. In dimension two `Stress/OscPlanar` uses four distinct positive frequencies, a local pressure and `Layers.small_response` to eliminate the second component within an interior box. This yields `axis 0` directly in the plane.
3. In dimension three `Stress/RotationSolution` handles both cases of the tangential horizontal rigid-motion space. In the nontrivial case two torque signs, a compact unit-torque correction and `rapid_drive` balance the torque. Remaining moments are eliminated using compact stresses. Fix the stress error before the vertical reduction in `vertical_interior`.
4. [InteriorEntry](../../NavierStokes/Theorems/InteriorEntry.lean#L40-L84) transforms the domain, control region and data by orthogonal reflection. The inverse preserves support, pressure, energy and both norms. The domain needs no symmetry.
5. A free solution from $x$ reaches $V$ at an intermediate time. `Domain.scalar_entry` needs only the target endpoint, so a constant target path need not solve the equation. `LerayHopf.join` joins at matching states. `Control.extend_target` treats $V$ targets directly and uses two half-tolerances in $L^2$ for other targets.

## Recorded checks

Lean 4.36.0 checked the expanded statement and unit ball instances in both dimensions with unit time and tolerance. The nine checks on `interiorDensity`, `scalar_reach_near`, `scalar_entry`, `Turns.entry`, `horizontal_entry`, `vertical_interior`, `layerDrives`, `H_subset_closure_V` and `exists_lerayHopf` returned only `propext`, `Classical.choice` and `Quot.sound`. An import of all 913 project modules in the dependency graph exposed private bodies. Traversal found 9,961 project constants and no tracking or gain dependency. The [alternative implication](InteriorImplication.md) was outside this proof. These checks used existing objects.
