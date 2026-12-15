# Reproducing the proof checks

Run [the main check](../tools/check.sh) from the repository root first. The checks below run locally. The [verification record](../state/verified.md) gives the dates and scope of the recorded runs.

## What the numbers count

- [Audit.lean](../tools/Audit.lean) checks the transitive axioms of every constant in every project module loaded by the root import. Generated declarations can occur in several modules.
- [check-proofs.sh](../tools/check-proofs.sh) traverses the types and proof terms of each root. It counts distinct project names, including the root. Each theorem below has its own overlapping dependency set.
- [recheck.sh](../tools/recheck.sh) exports the four theorems together, including the Lean and Mathlib definitions, axioms and theorems on which they depend.

| Paper | Project constants | Theorem bodies | Modules | Other main results used |
| --- | ---: | ---: | ---: | --- |
| 1.1 | 13596 | 11298 | 1157 | None |
| 1.2 | 13780 | 11460 | 1172 | 1.1 |
| 1.3 | 13401 | 11071 | 1100 | None |
| 1.4 | 9963 | 8240 | 779 | None |

The union contains 17,252 project constants. All four proofs share 8,009 of them. The following selection omits the namespace prefix `NavierStokes.` and includes indirect dependencies.

| Constants | Used by |
| --- | --- |
| `Domain.has_spectral`, `Energy.Galerkin.Modes.gram_eigenmode`, `Domain.stokesSolve_h2`, `Domain.stokesSolve_reg` | 1.1–1.4 |
| `Strong.StokesH2.physical_exists`, `Strong.Relative.local_solver`, `Pressure.pressure_iff`, `Domain.exists_lerayHopf` | 1.1–1.4 |
| `Domain.buildsLayers`, `Remainder.fast_existence`, `Domain.ShortDrive.prescribed` | 1.1–1.4 |
| `Domain.LerayHopf.eq_strong`, `Strong.regular_window`, `Iteration.schedule_exists` | 1.1, 1.2, 1.3 |
| `Observability.Heat.weighted_heat`, `Observability.Heat.slab_estimate`, `Observability.Heat.uniform_support`, `Linear.null_control`, `Linear.smooth_interior` | 1.1, 1.2, 1.3 |
| `Domain.prepare_normal`, `BoundaryDirection.Patch.wave_supply`, `BoundaryDirection.Patch.margin_transfer` | 1.1, 1.2 |
| `Domain.rampSolutions` | 1.2 |
| `Stress.Osc.horizontal_entry`, `Stress.Rotation.vertical_interior`, `Domain.scalar_entry` | 1.3, 1.4 |
| `Harmonic.planar_gap`, `Harmonic.spatial_gap` | 1.3 |

See the [proof guide](AuthorGuide.md) and [statement review](review/DefinitionAudit.md) for the mathematical roles of these results.

## Additional checks

Run these separately if memory is limited. They use executables from the pinned Lean distribution.

```sh
bash tools/recheck.sh modules
bash tools/recheck.sh kernel
bash tools/recheck.sh external
```

1. **Module checks.** Each invocation of `leanchecker` loads a fresh environment for one final module. Checking the entire theorem package in one process failed during development. Separate invocations passed.
2. **Kernel replay.** [Replay.lean](../tools/Replay.lean) reads private module data and rejects inconsistent duplicates. It starts with an environment containing only external dependencies. The Lean kernel rechecks the project in dependency order. The script compares the resulting declarations and checks the four roots' types, universe parameters and proof bodies.
3. **Independent checking.** The export passes directly to Nanoda. Its [configuration](../tools/nanoda.json) enables natural number and string extensions, treats any unapproved axiom as a hard error and selects all four theorem names for display. Hiding proof bodies in printed output does not suppress type checking.

The original build and kernel replay use the same Lean kernel implementation. Replay excludes 21 compiler-generated runtime helpers, including `_unsafe_rec` and `Mode.ctorIdx._impl`. The proof audit rejects unsafe and partial constants in the project dependencies of the four roots.

## Reproduce the dependency digests

The following command works after building. Use GNU SHA-256 utilities or replace `sha256sum` by `shasum -a 256`. Names are fully qualified, byte-sorted, unique and newline-terminated. Imported constants absent from the proof and its type do not enter the digest.

```sh
set -eo pipefail
report=$(mktemp)
NS_PROOF_DETAILS=1 bash tools/check-proofs.sh > "$report"
for name in boundaryTracking boundaryDensity interiorTracking interiorDensity; do
  printf '%s ' "$name"
  sed -n "s/^used by NavierStokes\\.${name}  //p" "$report" | LC_ALL=C sort -u | sha256sum
done
```

```text
boundaryTracking dc444972ead81086a7b17e0c2489cb60889680a2f07c60802114581731c6a8f7  -
boundaryDensity 6d1483d6f7b8d96178b519e7950e619b3036a99a6521d3500e4f613df22b37d1  -
interiorTracking 95773ec87db3cb0f6e8e187b6acd10fb74b75f654e738a8c935f4b6debf907ee  -
interiorDensity 0e71e889917a4bc93c0ffff7c4f1278098e29e3a513e9b28bd11ef7175698a98  -
```

Including dependencies from Lean and Mathlib gives 77,284, 77,470, 77,354 and 73,584 constants respectively. The [export comparison](ExportAudit.md) checked all names by two traversals.

## Comparing proof versions

An early version of Theorem 1.4 used 9,961 project constants including 8,239 theorems. Work on three-dimensional tracking added the first-derivative estimate `LeadingC1` in [ComplexResponse.lean](../NavierStokes/Layers/ComplexResponse.lean). The original `complex_response` now extracts its conclusion from `complex_response_c1`. The types of the original lemma and Theorem 1.4 stayed fixed.

A generated name can occur in more than one module. For example, six modules contain `Pressure.bodySlice.eq_1`. Replay compares the duplicates before counting distinct names. Adding examples left the four-root JSONL export unchanged in three recorded builds.

```sh
set -o pipefail
LEAN_NUM_THREADS=1 lake env leanexport NavierStokes -- \
  NavierStokes.boundaryTracking NavierStokes.boundaryDensity \
  NavierStokes.interiorTracking NavierStokes.interiorDensity | sha256sum
```

The recorded SHA-256 of this particular serialization was `3b95ba8b4b3d8f51a2edeb2975b8b526f42d72843a3fb339c153b18864069597`. Serialization order can depend on the platform and tools.

## Lean4Lean

Lean4Lean read the same export format as Nanoda. Direct binary imports encountered a header mismatch. A memory limit of 6,500,000 KiB proved insufficient, and a repeat with a higher limit succeeded. Run the verbose check on Linux with sufficient memory.

```sh
set -eo pipefail
export LEAN_NUM_THREADS=1
log=$(mktemp)
lake env leanexport NavierStokes -- \
  NavierStokes.boundaryTracking NavierStokes.boundaryDensity \
  NavierStokes.interiorTracking NavierStokes.interiorDensity |
  "$(lean --print-prefix)/bin/lean4lean" --verbose --import /dev/stdin > "$log" 2>&1
grep -E '^adding axiomDecl |^adding thmDecl NavierStokes\.(boundary|interior)(Tracking|Density)$|^checked ' "$log"
grep '^adding ' "$log" | cut -d' ' -f2 | LC_ALL=C sort | uniq -c
```

| Declaration kind | Nanoda | Lean4Lean |
| --- | ---: | ---: |
| Theorems with proof terms | 64337 | 64337 |
| Definitions | 14041 | 14041 |
| Opaque definitions | 2 | 2 |
| Inductive declarations | 1321 | 1321 |
| Constructors | 1439 | Grouped with inductives |
| Recursors | 1323 | Grouped with inductives |
| Quotient type and operations | 4 | 1 group |
| Axioms | 3 | 3 |
| Total | **82470** | **79705** |

The grouping accounts for the difference of 2,765 entries. The theorem, definition, opaque definition and axiom names agreed. Both checkers read the same exported data. See the [mathematical review](review/Delivery.md) for the separate question of correspondence with the paper.
