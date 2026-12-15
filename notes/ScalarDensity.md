# Proof of Theorem 1.4

The entry point is `NavierStokes.interiorDensity : NavierStokes.Targets.InteriorDensity` with type defined in `Equations/Targets.lean`. The direct proof is independent of Theorem 1.3 and the quantitative single-step improvements in Sections 11 and 13.

## Approximation with all force components

Starting at a prepared strong state, the slow trajectory of Section 3 approximates any target in $V$ arbitrarily well. `Layers/InnerConstruction` implements oscillatory cancellation and mean correction from Sections 4 and 5 and combines with `OuterConstruction` to establish `BuildsLayers`. `Remainder/ShortDrive` uses the slow trajectory, fast layers and strong remainder estimates of Section 6 to approximate in arbitrarily short time with all components available. For arbitrary data in $V$, first take an arbitrarily short free strong solution and select an intermediate prepared state. The argument for Section 7 fixes the final motion from rest, uses stability under small initial perturbations to attach the prefix and continues freely past the endpoint as needed. This bypasses local null control in the paper's fixed-time approximation step. `Control/VectorSteering` gives the result for arbitrary time intervals and tolerances.

## Two coordinate directions

In the plane the force is horizontal. Line-integral cancellation in Section 10 produces four waves at separated temporal frequencies whose mean stress eliminates the other component. In three dimensions the force is vertical. If a nonzero vertical rotational symmetry exists, two oscillatory modes with opposite torques produce a trajectory with balanced moments. The fast strong remainder and free final interval make terminal error arbitrarily small. Without rotational symmetry the torque condition is automatic. Exterior moments and compactly supported stress then handle the remaining components. The results `Stress.Osc.horizontal_entry` and `Stress.Rotation.vertical_interior` use the actual drives constructed in `Layers/InnerDrives`.

For a unit direction $e$ reflect across the hyperplane normal to the difference between $e$ and the selected coordinate vector, using the identity when they coincide. Transform the domain, control region and states together. Orthogonal conjugation of the weak gradient preserves the $L^2$ and $H^1$ norms, Dirichlet closure, divergence, weak equation with pressure and energy inequality. Composing the scalar control with the reflection pulls it back to the prescribed direction. See the `Equations/Rotation` modules and `Theorems/InteriorEntry`.

## Rough data and targets

For any $T>0$ choose $a\in(0,T)$ at which an unforced Leray–Hopf solution belongs to $V$. Approximate the $V$ target on $(a,T)$ in the prescribed direction. Compact support inside the open space-time cylinder permits extension by zero on the prefix, followed by concatenation of the equations and energy inequalities. Strict $H^1$ error gives strict $L^2$ error for a target in $V$. For every other target in $H$, use density of $V$ in $H$ and split the tolerance equally between approximation of the target and the control error. No global three-dimensional strong solution or weak uniqueness is assumed.
