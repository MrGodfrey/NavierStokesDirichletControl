# Verification of Theorems 1.1–1.4

All four declarations passed the build, statement tests and dependency audit. The reviewed proof snapshot has identifier `b12744f2f3afbd0ad351ea48cd61deabd23e461e`. The English release keeps its Lean files and dependency locks unchanged. The [release checksums](baseline.sha256) cover the public project brief, the manuscript, the proof sketch and their typesetting dependencies.

## Results and scope

| Paper | Closed theorem | Evidence about its statement |
| --- | --- | --- |
| 1.1 | [`boundaryTracking`](../NavierStokes/Theorems/BoundaryTracking.lean) | [Normal control, general admissible initial data, smooth subpatch control for homogeneous data](../notes/review/Theorems11and12.md) |
| 1.2 | [`boundaryDensity`](../NavierStokes/Theorems/BoundaryDensity.lean) | [Terminal continuity, strict errors and exact trace for regular targets](../notes/review/BoundaryImplication.md) |
| 1.3 | [`interiorTracking`](../NavierStokes/Theorems/InteriorTracking.lean) | [Prescribed direction and prescribed free solution](../notes/review/Theorem13.md) |
| 1.4 | [`interiorDensity`](../NavierStokes/Theorems/InteriorDensity.lean) | [Prescribed positive time and the full Sobolev error for form-space targets](../notes/review/Theorem14.md) |

The [definition review](../notes/review/DefinitionAudit.md) and [joint review](../notes/review/Delivery.md) compare the propositions with the paper. Each applies in dimensions two and three. The two tracking results give equality at every point of the closed terminal interval. The theorems assume neither uniqueness of weak solutions nor global regularity in three dimensions.

## Recorded builds

The original Linux verification started with an empty build directory and compiled the dependencies from source. A separate Apple Silicon build reused nine external dependencies after checking their locked revisions and rebuilt all 1,505 project modules. Both checks used Lean 4.36.0 (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`).

The [audit](../tools/Audit.lean) checked 16,865 theorem declarations including generated auxiliaries. Each root depends on exactly `propext`, `Classical.choice` and `Quot.sound`. The [statement tests](../tools/Statements.lean) separately check expanded types and nontrivial examples. The [proof traversal](../tools/check-proofs.sh) checks private theorem bodies and rejects project axioms, missing bodies, unsafe or partial dependencies and example inputs. The four project dependency digests matched across platforms.

## Replay and independent checking

- The kernel reconstructed 21,750 distinct mathematical declarations, including 16,796 theorem bodies. It compared the root types, universe parameters and proof terms. Generated duplicates were checked for consistency. It skipped 21 compiler runtime helpers outside the four dependency sets.
- Nanoda checked 82,470 declarations without errors on both platforms. Lean4Lean independently checked 79,705 groups on Linux. The [counts](../notes/ProofChecks.md) include 64,337 theorems in each case. The difference comes from grouping inductives and quotient operations.
- The [dependency comparison](../notes/ExportAudit.md) traversed both the kernel environment and the proof export. The sorted lists of 305,692 root–dependency pairs agreed byte for byte.

These measurements refer to the proof snapshot above. The release preserves the verified Lean sources and dependency locks. The [main verification command](../tools/check.sh) was rerun with the release checksums. See the [chronology](verified.md) and [reproduction commands](../README.md#build-and-verify).
