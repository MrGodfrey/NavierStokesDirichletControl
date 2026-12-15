# Project status

The four main proofs are complete. See the [theorem index](README.md#main-theorems-in-lean), [proof guide](notes/AuthorGuide.md) and [verification record](state/acceptance.md). The [initial plan](PLAN.md) and [development history](notes/BuildHistory.md) describe earlier stages.

All four entry points are available through `import NavierStokes`. Theorem 1.2 uses Theorem 1.1. The two interior theorems share the approximation argument and have separate proofs. The project also checks the implication from 1.3 to 1.4.

To reproduce the results, use the pinned toolchain and run `bash tools/check.sh` at the repository root. See [additional checks](notes/ProofChecks.md) for replay and independent verification. The [machine-readable status](state/progress.json) describes the verified snapshot.
