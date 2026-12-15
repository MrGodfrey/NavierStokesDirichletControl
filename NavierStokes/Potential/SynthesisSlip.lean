module

public import NavierStokes.Potential.SynthesisProducts

/-!
# The quadratic slip of a single mode

The coordinate directions used by wallDiff are the tangent projections
of the Euclidean axes. Thus the tangential derivative in direction A is
the sum of these derivatives weighted by A's components, and the
Levi-Civita derivative is its tangential projection.
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace NavierStokes.Domain

abbrev WallScalar (d : ℕ) := ℝ → Point d → ℝ
abbrev WallComponents (d : ℕ) := Fin d → WallScalar d

variable {d : ℕ} (D : Domain d)

def normalFamily (i : Fin d) : WallScalar d := fun _ x => D.normalExtension x i

def projectWall (A : WallComponents d) (i : Fin d) : WallScalar d :=
  A i - D.normalFamily i * ∑ j, D.normalFamily j * A j

def wallAdvection (A : WallComponents d) (i : Fin d) : WallScalar d :=
  ∑ j, A j * D.tangential j (A i)

def wallExpansion (A : WallComponents d) (i : Fin d) : WallScalar d :=
  ∑ j, A i * D.tangential j (A j)

/-- The mean slip contribution at unit frequency, component by component. -/
def slip (A : WallComponents d) (i : Fin d) : WallScalar d :=
  (-1/4 : ℝ) • (D.projectWall (D.wallAdvection A) i + (2 : ℝ) • D.wallExpansion A i)

def surfaceGrad (F : WallScalar d) : WallComponents d := fun i => D.tangential i F

def WallMode.components {D : Domain d} {B : Set (Point d)} {I : Set ℝ}
    (P : D.WallMode B I) : WallComponents d := fun i t x => P.U t x i

theorem normalFamily_smooth (i : Fin d) : D.ScalarFamily (D.normalFamily i) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    (D.normalExtension_smooth.comp contDiff_snd)).contDiffOn

theorem slip_apply (A : WallComponents d) (i : Fin d) (t : ℝ) (x : Point d) :
    D.slip A i t x = (-1/4 : ℝ) *
      ((∑ j, A j t x * D.wallDiff j (A i t) x) -
        D.normalExtension x i * (∑ k, D.normalExtension x k *
          ∑ j, A j t x * D.wallDiff j (A k t) x) +
        2 * ∑ j, A i t x * D.wallDiff j (A j t) x) := by
  simp only [slip,projectWall,wallAdvection,wallExpansion,normalFamily,tangential,
    Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,smul_eq_mul,Finset.sum_apply]

variable {D} {I : Set ℝ} {k j : ℕ}

theorem WallLimit.project {A : WallComponents d} {U : ℕ → WallComponents d}
    (h : ∀ i, D.WallLimit I k j (fun n => U n i) (A i))
    (hc : IsCompact I) (i : Fin d) :
    D.WallLimit I k j (fun n => D.projectWall (U n) i) (D.projectWall A i) := by
  have hn (l) := WallLimit.const (I := I) (k := k) (j := j) (D.normalFamily_smooth l)
  exact (h i).sub ((hn i).mul (WallLimit.sum Finset.univ
    (u := fun l => D.normalFamily l * A l) (U := fun l n => D.normalFamily l * U n l)
    (fun l => (hn l).mul (h l) hc)) hc) hc

theorem WallLimit.slip {A : WallComponents d} {U : ℕ → WallComponents d}
    (h : ∀ i, D.WallLimit I (k+1) j (fun n => U n i) (A i))
    (hc : IsCompact I) (i : Fin d) :
    D.WallLimit I k j (fun n => D.slip (U n) i) (D.slip A i) := by
  have hu (l) : D.WallLimit I k j (fun n => D.wallAdvection (U n) l) (D.wallAdvection A l) :=
    WallLimit.sum Finset.univ (u := fun r => A r * D.tangential r (A l))
      (U := fun r n => U n r * D.tangential r (U n l))
      (fun r => (h r).lower.mul ((h l).diff r) hc)
  have hv : D.WallLimit I k j (fun n => D.wallExpansion (U n) i) (D.wallExpansion A i) :=
    WallLimit.sum Finset.univ (u := fun r => A i * D.tangential r (A r))
      (U := fun r n => U n i * D.tangential r (U n r))
      (fun r => (h i).lower.mul ((h r).diff r) hc)
  exact ((WallLimit.project (U := fun n => D.wallAdvection (U n)) hu hc i).add
    (hv.smul 2 hc)).smul (-1/4) hc

theorem slip_smooth {A : WallComponents d} (h : ∀ i, D.ScalarFamily (A i)) (i : Fin d) :
    D.ScalarFamily (D.slip A i) :=
  (WallLimit.slip (k := 0) (j := 0) (U := fun _ => A)
    (fun l => WallLimit.const (h l)) isCompact_empty i).smooth

theorem slip_runge [NeZero d] {B : Set (Point d)} (hB : D.IsInteriorControl B)
    {a b : ℝ} (hab : a < b) {f : WallScalar d} (hf : D.ScalarFamily f)
    (hs : tsupport f ⊆ Ioo a b) (k j : ℕ) :
    ∃ P : ℕ → D.WallMode B (Ioo a b), ∀ i, D.WallLimit (Icc a b) k j
      (fun n => D.slip (P n).components i) (D.slip (D.surfaceGrad f) i) := by
  obtain ⟨P,hP⟩ := time_runge_trace hB hab hf hs (k+1) j
  exact ⟨P,WallLimit.slip (U := fun n => (P n).components) hP isCompact_Icc⟩

end NavierStokes.Domain
