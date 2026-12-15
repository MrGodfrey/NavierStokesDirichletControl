# Scope of the formalization

The project formalizes Theorems 1.1–1.4 of [Small time global controllability of Navier–Stokes equations](paper/main.pdf). The numbering follows the [manuscript source](paper/main.tex). The [proof sketch](paper/proof-sketch.pdf) describes the argument in the paper. The [guide to the formal proof](notes/AuthorGuide.md) explains where the two arguments differ.

## Mathematical requirements

Work in dimension two or three on any bounded connected open set with smooth boundary. Keep the specified time, initial data, control region and, for interior control, the prescribed direction. In three dimensions the free reference includes its given continuation. The tracked velocity must agree with it at every time in the closed final interval. No uniqueness or global regularity of weak solutions is assumed.

For boundary control, retain the full closure of admissible data and the possibility of nonzero normal trace. For initial data in the homogeneous space, include the smooth control on any prescribed open subpatch. The density result requires strong continuity at the terminal time. When the target has the requisite regularity, the same trajectory must attain the strict full Sobolev error bound and the prescribed trace.

For distributed control, require one smooth real function compactly supported in the designated open cylinder. The force acts along any fixed unit vector. The velocity obeys the Leray–Hopf energy inequality, and the stronger approximation statement applies to every target in the form space.

## Evidence

Each main declaration has a closed type. The proof may use a different argument from the manuscript. Every analytic input used in that argument must have a checked proof. Review the [quantifiers](NavierStokes/Equations/Targets.lean), [solution concepts](NavierStokes/Equations/Weak.lean) and [expanded statement checks](tools/Statements.lean) together. In particular, a successful build alone cannot determine whether a definition captures the intended mathematical object.

The checks cover the complete import tree, the actual proof dependencies, the locked library versions and the axiom set. See the [verification report](state/acceptance.md). Extensions in remarks, including oblique boundary actuation and controlled reference trajectories, lie outside the four targets.
