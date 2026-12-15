module

public import NavierStokes.Stress.JetTest
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Formal adjoint on a planar patch

The integration by parts formula is for Lebesgue area in graph coordinates.
The function on which the differential expression acts need only be smooth
on the patch, since every derivative of the test factor stays in K.
-/

@[expose] public section

namespace NavierStokes.Stress.HarmonicJet

noncomputable section

open Set MeasureTheory
open scoped ContDiff

variable {K U : Set Plane} {h f : Scalar} {u : Row → Scalar}

/-- Transfer derivatives in reverse order, picking up a minus sign per step. -/
def adjIter : List Bool → Scalar → Scalar
  | [], h => h
  | i :: l, h => -D i (adjIter l h)

def adjoint (u : Row → Scalar) (ζ : Scalar) : Scalar :=
  fun x => ∑ i, adjIter (directions i) (u i * ζ) x

theorem D_global (hh : ContDiff ℝ ∞ h) (i : Bool) : ContDiff ℝ ∞ (D i h) :=
  contDiffOn_univ.mp (D_smooth isOpen_univ hh.contDiffOn i)

theorem D_support (i : Bool) (h : Scalar) : tsupport (D i h) ⊆ tsupport h :=
  tsupport_fderiv_apply_subset ℝ _

theorem adjIter_smooth (l : List Bool) (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (adjIter l h) := by
  induction l with
  | nil => exact hh
  | cons i l ih => exact (D_global ih i).neg

theorem adjIter_support (l : List Bool) (h : Scalar) : tsupport (adjIter l h) ⊆ tsupport h := by
  induction l with
  | nil => exact Subset.rfl
  | cons i l ih =>
    rw [adjIter, tsupport_neg]
    exact (D_support i _).trans ih

theorem adjoint_smooth (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (adjoint u h) :=
  ContDiff.sum fun i _ => adjIter_smooth _ ((hu i).mul hh)

theorem adjoint_support (hk : IsClosed K) (hu : ∀ i, tsupport (u i) ⊆ K) (h : Scalar) :
    tsupport (adjoint u h) ⊆ K := by
  apply closure_minimal _ hk
  intro x hx
  by_contra hn
  apply hx
  refine Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport ?_
  exact fun hm => hn (hu i (tsupport_mul_subset_left (adjIter_support _ _ hm)))

theorem pair_integrable (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ K) (hf : ContDiffOn ℝ ∞ f U) :
    Integrable (fun x => h x * f x) volume :=
  (SmoothKernel.smooth_cutoff ho h f hh (hs.trans hku) hf).continuous.integrable_of_hasCompactSupport
    (hk.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left.trans hs))

theorem D_ibp (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ K) (hf : ContDiffOn ℝ ∞ f U) (i : Bool) :
    (∫ x, h x * D i f x) = ∫ x, (-D i h) x * f x := by
  simp only [Pi.neg_apply, neg_mul, integral_neg]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (pair_integrable ho hk hku (D_global hh i) ((D_support i _).trans hs) hf)
    (pair_integrable ho hk hku hh hs (D_smooth ho hf i))
    (pair_integrable ho hk hku hh hs hf)
    (fun x _ => hh.differentiable (by simp) x)
    (fun x hx => (hf.contDiffAt (ho.mem_nhds (hku (hs hx)))).differentiableAt (by simp))

theorem iter_ibp (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hh : ContDiff ℝ ∞ h) (hs : tsupport h ⊆ K) (hf : ContDiffOn ℝ ∞ f U)
    (l : List Bool) :
    (∫ x, h x * iter l f x) = ∫ x, adjIter l h x * f x := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [iter, ih (D_smooth ho hf i), adjIter]
    exact D_ibp ho hk hku (adjIter_smooth l hh) ((adjIter_support l h).trans hs) hf i

theorem adjoint_identity (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hs : ∀ i, tsupport (u i) ⊆ K)
    (hh : ContDiff ℝ ∞ h) (hf : ContDiffOn ℝ ∞ f U) :
    (∫ x, h x * op u f x) = ∫ x, adjoint u h x * f x := by
  have hc (i) : ContDiff ℝ ∞ (u i * h) := (hu i).mul hh
  have ht (i) : tsupport (u i * h) ⊆ K := tsupport_mul_subset_left.trans (hs i)
  have he (x) : h x * op u f x = ∑ i, (u i * h) x * row i f x := by
    rw [op, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, ← mul_assoc, mul_comm (h x)]
  simp only [he, row, adjoint, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => pair_integrable ho hk hku (hc i) (ht i)
      (iter_smooth ho hf (directions i))),
    integral_finsetSum _ (fun i _ => pair_integrable ho hk hku
      (adjIter_smooth (directions i) (hc i)) ((adjIter_support _ _).trans (ht i)) hf)]
  exact Finset.sum_congr rfl fun i _ => iter_ibp ho hk hku (hc i) (ht i) hf (directions i)

/-- The choice ζ=Lf gives a strictly positive test integral. -/
theorem adjoint_nonzero (ho : IsOpen U) (hk : IsCompact K) (hku : K ⊆ U)
    (hu : ∀ i, ContDiff ℝ ∞ (u i)) (hs : ∀ i, tsupport (u i) ⊆ K)
    (hn : ∃ i, ∃ x ∈ U, u i x ≠ 0) :
    ∃ ζ : Scalar, ContDiff ℝ ∞ ζ ∧ tsupport ζ ⊆ K ∧
      ∃ x ∈ U, adjoint u ζ x ≠ 0 := by
  obtain ⟨φ, hφ, _, _, x, _, hx⟩ := op_nonzero ho u hn
  have hζ := op_smooth hu hφ
  have ht := op_support hk.isClosed hs φ
  refine ⟨op u φ, hζ, ht, ?_⟩
  have pos : 0 < ∫ y, op u φ y * op u φ y :=
    integral_pos_of_integrable_nonneg_ne_zero (hζ.continuous.mul hζ.continuous)
      (pair_integrable ho hk hku hζ ht hζ.contDiffOn)
      (fun _ => mul_self_nonneg _) (mul_ne_zero hx hx)
  rw [adjoint_identity ho hk hku hu hs hζ hφ.contDiffOn] at pos
  by_contra! hz
  have he (y : Plane) : adjoint u (op u φ) y = 0 := by
    by_cases hy : y ∈ U
    · exact hz y hy
    · exact image_eq_zero_of_notMem_tsupport
        (fun h => hy (hku (adjoint_support hk.isClosed hs _ h)))
  simp [he] at pos

variable {a b J : Scalar}

/-- One nontrivial compactly supported test works for every harmonic function on the patch. -/
theorem exists_test (ho : IsOpen U) (hne : U.Nonempty) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ∃ ψ : Scalar, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      (∃ x ∈ U, ψ x ≠ 0) ∧
      ∀ d, HarmonicOnPatch d U → (∫ x, ψ x * normalTrace a b d x) = 0 := by
  obtain ⟨K, u, hk, hku, h, hn, he⟩ := annihilator ho hne ha hb
  have hu := fun i => (h i).1
  have hs := fun i => (h i).2
  obtain ⟨ζ, hζ, _, hz⟩ := adjoint_nonzero ho hk hku hu hs hn
  have ht := adjoint_support hk.isClosed hs ζ
  refine ⟨adjoint u ζ, adjoint_smooth hu hζ, hk.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hku, hz, ?_⟩
  intro d hd
  have hd' : ContDiffOn ℝ ∞ (normalTrace a b d) U := weighted_smooth ho ha hb hd.1 0
  rw [← adjoint_identity ho hk hku hu hs hζ hd']
  have hzero : op u (normalTrace a b d) = 0 := funext (he d hd)
  simp [hzero]

/-- Absorb the chart's smooth area density into the two coefficients before
constructing the differential expression. This avoids dividing by J. -/
theorem exists_weighted_test (ho : IsOpen U) (hne : U.Nonempty) (ha : ContDiffOn ℝ ∞ a U)
    (hb : ContDiffOn ℝ ∞ b U) (hJ : ContDiffOn ℝ ∞ J U) :
    ∃ ψ : Scalar, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      (∃ x ∈ U, ψ x ≠ 0) ∧
      ∀ d, HarmonicOnPatch d U → (∫ x, J x * ψ x * normalTrace a b d x) = 0 := by
  obtain ⟨ψ, hc, hk, hs, hn, he⟩ := exists_test ho hne (hJ.mul ha) (hJ.mul hb)
  refine ⟨ψ, hc, hk, hs, hn, fun d hd => ?_⟩
  rw [← he d hd]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [normalTrace, Pi.mul_apply, Pi.add_apply]
  ring

end
end NavierStokes.Stress.HarmonicJet
