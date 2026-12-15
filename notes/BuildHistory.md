# Development history

This retrospective distinguishes early conditional reductions from the completed [theorems](../README.md#main-theorems-in-lean). The [chronology](../state/verified.md) lists the checks associated with the main milestones.

## Mathematical foundations

The first build contained a selection lemma for successive intervals. The next stage fixed the targets, the Euclidean domain, the weak derivative graph, traces, the zero solution and pressure on the open cylinder. Early checks addressed the algebra of the compact stress, the frequency separation bound, energy corrections and the iteration schedule.

The analysis then established flattening of the boundary, zero extension, Poincaré estimates, compact embeddings into $L^2$ and $L^4$, the global trace bound and trace uniqueness. Pressure recovery, dual approximation, projection tails and smooth solenoidal density supplied the analytic inputs to the weak formulation. The [original dependency survey](DependencyAudit.md) records which arguments required project-specific proofs.

## From conditional results to solutions

Finite and countable concatenation required cancellation of internal traces and one distributional pressure across the joins. The strong continuity argument used a monotone envelope. Galerkin compactness, passage to the energy inequality and pressure recovery gave actual Leray–Hopf solutions. The initial-time estimate for data in $V$ supplied a separate [deduction of interior density from tracking](review/InteriorImplication.md).

The boundary problem also required equality of the two admissible closures, preparation of general data and control of the terminal trace. The ramp and hold were combined in one interval. These steps made the reduction from boundary tracking to boundary density unconditional once tracking was proved.

## Regularity and control

The spectral construction and Stokes estimates supplied strong evolution and continuation. Local weak–strong uniqueness identified a regular interval of the prescribed free reference. A weighted heat estimate and an adjoint estimate led to localized observability, duality and smooth linear controls. The [observability review](review/Observation.md) distinguishes the terminal test class used in the proof from broader versions.

The slow transport construction, oscillating layers and the strong remainder estimate gave short vector motions. Stability of a fixed terminal motion converted these to prescribed-time approximations. The enlarged domain supplied smooth vector boundary entry. Separate calculations established the planar modes, three-dimensional moment corrections, compact stress and the normal boundary replacement.

## Closing the main statements

The first complete interior result was density. Planar tracking followed, then the three-dimensional response estimate and tracking in every direction. A stronger first-derivative bound for the complex response changed the dependency list of the earlier density proof without changing its type.

Normal boundary tracking required uniform estimates for the high-frequency potential, the outer correction, the residual and its pairing with an adjoint. The gain and iteration closed the last tracking argument. The terminal trace construction then supplied boundary density.

Finally, examples tested nonzero normal traces, nontrivial data on arbitrarily small patches, interior swirl and equivalent formulations of free solutions. The proof audit checks that no example is used as an input to a main theorem. See [proof checks](ProofChecks.md) and the [export comparison](ExportAudit.md).
