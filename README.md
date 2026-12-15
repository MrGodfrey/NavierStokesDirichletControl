# Small-time global controllability of the Navier–Stokes equations

[![Lean 4.36.0](badges/lean.svg)](lean-toolchain)
[![Mathlib 4.36.0](badges/mathlib.svg)](lake-manifest.json)
[![4 of 4 theorems verified](badges/results.svg)](state/acceptance.md)
[![Kernel replay passed](badges/kernel.svg)](tools/Replay.lean)
[![Nanoda and Lean4Lean passed](badges/checkers.svg)](notes/ProofChecks.md)

Can a single scalar control steer a viscous incompressible fluid onto a prescribed free trajectory in arbitrarily short time? This Lean 4 development proves that it can, on any smooth bounded connected domain in two or three dimensions. The control can prescribe the **normal velocity on an open boundary patch** or apply an **interior force in a fixed direction**.

[Read the paper](paper/main.pdf) · [Proof sketch](paper/proof-sketch.pdf) · [Guide to the Lean proof](notes/AuthorGuide.md) · [Verification report](state/acceptance.md)

## Main theorems in Lean

The [root module](NavierStokes.lean) exports all four theorems. Each **statement** link opens the proposition with its full quantifiers. The **proof** links open the declarations that establish those propositions.

| Paper | Result | Statement | Proof in `NavierStokes` |
|:--|:--|:--|:--|
| [1.1](paper/main.tex#L158-L168) | Exact tracking by normal boundary control | [`BoundaryTracking`](NavierStokes/Equations/Targets.lean#L60-L68) | [`boundaryTracking`](NavierStokes/Theorems/BoundaryTracking.lean#L19) |
| [1.2](paper/main.tex#L206-L217) | Boundary density at a prescribed time | [`BoundaryDensity`](NavierStokes/Equations/Targets.lean#L72-L75) | [`boundaryDensity`](NavierStokes/Theorems/BoundaryDensity.lean#L16) |
| [1.3](paper/main.tex#L246-L253) | Exact tracking by one scalar interior control | [`InteriorTracking`](NavierStokes/Equations/Targets.lean#L79-L84) | [`interiorTracking`](NavierStokes/Theorems/InteriorTracking.lean#L17) |
| [1.4](paper/main.tex#L257-L266) | Interior density at a prescribed time | [`InteriorDensity`](NavierStokes/Equations/Targets.lean#L87-L91) | [`interiorDensity`](NavierStokes/Theorems/InteriorDensity.lean#L42) |

```lean
import NavierStokes

open NavierStokes

#check (boundaryTracking : Targets.BoundaryTracking)
#check (boundaryDensity  : Targets.BoundaryDensity)
#check (interiorTracking : Targets.InteriorTracking)
#check (interiorDensity  : Targets.InteriorDensity)

#print Targets.InteriorTracking
#print axioms interiorTracking
```

For example, the statement of Theorem 1.3 in [`Targets.lean`](NavierStokes/Equations/Targets.lean#L79-L84) reads

```lean
def InteriorTracking : Prop :=
  ∀ (d : ℕ), (d = 2 ∨ d = 3) → ∀ (D : Domain d) (e : Point d), ‖e‖ = 1 →
    ∀ ω₀ : Set (Point d), D.IsInteriorControl ω₀ →
      ∀ (τ T : ℝ), 0 < τ → τ < T → ∀ x ∈ D.H, ∀ v : D.Path, D.Free v 0 T →
        ∃ (ζ : SpaceTime d → ℝ) (u : D.Path), InteriorControl ω₀ 0 τ ζ ∧
          D.LerayHopf x (scalarForce e ζ) u 0 T ∧ ∀ t ∈ Icc τ T, u t = v t
```

The direction $e$ is fixed before the control region is chosen. The last clause requires equality at **every** time in $[\tau,T]$, including both endpoints. The reference is the given free Leray–Hopf solution, with its prescribed continuation. Neither tracking result assumes uniqueness of three-dimensional weak solutions or global strong regularity.

For Theorem 1.1 the initial velocity may lie in the full admissible space $L^2_\gamma$. With initial data in $H$, the normal control can be smooth and compactly supported on any prescribed nonempty open subpatch. Both density results give strict $L^2$ error bounds at the specified time and [stronger $H^1$ bounds for regular targets](NavierStokes/Equations/Targets.lean#L42-L52). Theorem 1.2 also gives strong terminal continuity and, for a target in $V_{\Gamma,\mathbf n}$, its exact terminal trace.

The definitions of [domains](NavierStokes/Spaces/Domain.lean#L43), [velocity and trace spaces](NavierStokes/Spaces/Trace.lean#L100-L136), [controls](NavierStokes/Equations/Targets.lean#L22-L37) and [weak solutions with pressure](NavierStokes/Equations/Weak.lean#L55-L142) specify the mathematical meaning of these declarations.

## Build and verify

Install Git, Bash and [elan](https://github.com/leanprover/elan). From the repository root, run

```bash
lake build NavierStokes
bash tools/check.sh
```

The first build needs network access for the pinned toolchain and dependencies. Keep the supplied lockfile. For a source build without the Mathlib cache, use `MATHLIB_NO_CACHE_ON_UPDATE=1 LEAN_NUM_THREADS=3 bash tools/check.sh`. This can take several hours.

A successful check exits with status 0 and prints four `verified` lines. For additional local checks after the build, run

```bash
bash tools/recheck.sh modules
bash tools/recheck.sh kernel
bash tools/recheck.sh external
```

## Verification evidence

The badges summarize the recorded checks for this source snapshot. They are static and link to the underlying evidence or configuration.

| Check | Recorded outcome |
|:--|:--|
| [Build and axiom audit](tools/Audit.lean) | 1,505 project modules and 16,865 theorem declarations including generated auxiliaries |
| [Statement tests](tools/Statements.lean) | All four expanded propositions checked, including support, strict errors and endpoint conditions |
| [Proof dependencies](tools/check-proofs.sh) | No placeholders, project axioms, missing theorem bodies or dependencies on example modules in the four proofs |
| [Lean kernel replay](tools/Replay.lean) | 21,750 distinct mathematical declarations matched, including the four proof terms |
| [Nanoda and Lean4Lean](notes/ProofChecks.md) | 82,470 declarations and 79,705 grouped declarations respectively, with 64,337 theorems in each count |
| [Dependency comparison](notes/ExportAudit.md) | All 305,692 pairs of theorem roots and dependency names matched |

All four proofs depend only on `propext`, `Classical.choice` and `Quot.sound` as axioms. The [mathematical review](notes/review/DefinitionAudit.md) compares the formal definitions with the paper. The proof follows the return method and oscillating boundary layer construction, with [changes to several intermediate arguments](notes/AuthorGuide.md). The scope is Theorems 1.1–1.4. Additional claims in the paper's remarks require separate verification.

## Reading the repository

- [Paper and proof sketch](paper/) contain the PDFs, LaTeX sources and build dependencies. Run `latexmk -pdf main.tex` and `latexmk -pdf proof-sketch.tex` inside `paper/`.
- [Proof guide](notes/AuthorGuide.md) maps the sixteen sections to Lean modules and explains the alternative arguments.
- [Review notes](notes/review/) document checks of individual estimates, definitions and proof dependencies.
- [Reproduction details](notes/ProofChecks.md) explain the independent checkers and the different declaration counts.

AI tools assisted with the formalization and its review. The checks reported here concern the formal statements and proof terms. The correspondence between those statements and the mathematics in the paper remains a matter for mathematical review.
