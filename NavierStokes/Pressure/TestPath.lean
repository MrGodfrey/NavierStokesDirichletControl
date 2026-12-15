module

public import NavierStokes.Pressure.Evolution
public import NavierStokes.Spaces.HField
public import NavierStokes.Spaces.ConvectionSkew

/-!
# A solenoidal spacetime test as a path in the Sobolev graph

The value and all first spatial derivatives are represented by their
actual time slices. The graph topology therefore gives continuity of
the path without any choice of representatives for a general velocity.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ}

/-- Weak equation for time-dependent graph tests, with viscosity one. -/
def GraphWeak (hd : d = 2 ∨ d = 3) (v : ℝ → D.VGraph) (F : ℝ → D.VDual) (a b : ℝ) : Prop :=
  ∀ φ : ℝ → D.VGraph, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t, -⟪D.VEmbed (deriv φ t), D.VEmbed (v t)⟫ + ⟪(φ t).val.snd, (v t).val.snd⟫ +
      D.trilinear hd (v t) (v t) (φ t) - F t (φ t) ∂timeMeasure a b) = 0

variable (X : Fin d → D.Test a b)

def testField (t : ℝ) (x : Point d) : Point d :=
  WithLp.toLp 2 fun i => X i (t,x)

theorem testField_smooth (t : ℝ) : ContDiff ℝ ∞ (testField X t) :=
  contDiff_euclidean.mpr fun i => (X i).contDiff.comp (contDiff_const.prodMk contDiff_id)

theorem testField_spatial (φ : D.Test a b) (t : ℝ) (x : Point d) (j : Fin d) :
    fderiv ℝ (fun y => φ (t,y)) x (axis j) = Domain.dx j φ (t,x) := by
  have h := (φ.contDiff.differentiable (by simp) (t,x)).hasFDerivAt.comp x
    ((hasFDerivAt_const (𝕜 := ℝ) t x).prodMk (hasFDerivAt_id x))
  refine Eq.trans ?_ (dx_apply j φ (t,x)).symm
  exact congrArg (fun L : Point d →L[ℝ] ℝ => L (axis j)) h.fderiv

theorem testField_dx (t : ℝ) (x : Point d) (j : Fin d) :
    fderiv ℝ (testField X t) x (axis j) = testField (fun i => Domain.dx j (X i)) t x := by
  ext i
  have h := (EuclideanSpace.proj i : Point d →L[ℝ] ℝ).hasFDerivAt.comp x
    (((testField_smooth X t).differentiable (by simp)) x).hasFDerivAt
  exact (congrArg (fun L : Point d →L[ℝ] ℝ => L (axis j)) h.fderiv.symm).trans
    (testField_spatial (X i) t x j)

theorem testField_support (t : ℝ) :
    HasCompactSupport (testField X t) ∧ tsupport (testField X t) ⊆ D.carrier := by
  let K := ⋃ i, Prod.snd '' tsupport (X i)
  have hk : IsCompact K := isCompact_iUnion fun i =>
    (X i).hasCompactSupport.isCompact.image continuous_snd
  have hs : tsupport (testField X t) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro x hx
    by_contra h
    apply hx
    ext i
    exact image_eq_zero_of_notMem_tsupport (f := X i) (x := (t,x)) fun hi =>
      h (mem_iUnion.mpr ⟨i, (t,x), hi, rfl⟩)
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  intro x hx
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp hx
  exact ((X i).tsupport_subset hz).2

def testVelocity (t : ℝ) : D.Velocity := ∑ i, moving D i (coefficient (X i)) t

theorem testVelocity_ae (t : ℝ) : ⇑(testVelocity X t) =ᵐ[D.bulk] testField X t := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => moving_ae D i (coefficient (X i)) t)] with x hx
  rw [Finset.sum_apply]
  exact (Finset.sum_congr rfl fun i _ => hx i).trans (Domain.sum_axis (testField X t x))

theorem testVelocity_continuous : Continuous (testVelocity X) :=
  continuous_finsetSum _ fun i _ => moving_continuous D i (coefficient (X i))

def testJet (t : ℝ) : D.Jet (Point d) :=
  WithLp.toLp 2 (testVelocity X t, WithLp.toLp 2 fun j =>
    testVelocity (fun i => Domain.dx j (X i)) t)

theorem testJet_represents (t : ℝ) : D.Represents (testJet X t) (testField X t) := by
  refine ⟨testField_smooth X t, testVelocity_ae X t, fun j => ?_⟩
  simp_rw [testField_dx]
  exact testVelocity_ae _ t

variable (hx : divTest X = 0)

theorem testJet_mem (hx : divTest X = 0) (t : ℝ) : testJet X t ∈ D.VGraph := by
  refine (D.mem_VGraph_iff _).mpr ⟨D.smoothSolenoidal_subset_V ?_, (testJet_represents X t).hasGrad⟩
  obtain ⟨hc,hs⟩ := testField_support X t
  refine ⟨_, testField_smooth X t, hc, hs, testVelocity_ae X t, fun x => ?_⟩
  change ∑ i, fderiv ℝ (fun y => X i (t,y)) x (axis i) = 0
  simp_rw [testField_spatial, ← divTest_apply, hx]
  rfl

def testPath (t : ℝ) : D.VGraph := ⟨testJet X t, testJet_mem X hx t⟩

theorem testPath_value (t : ℝ) : D.VEmbed (testPath X hx t) = testVelocity X t := rfl

theorem testPath_grad (t : ℝ) (j : Fin d) :
    (testPath X hx t).val.snd j = testVelocity (fun i => Domain.dx j (X i)) t := rfl

theorem testPath_continuous : Continuous (testPath X hx) := by
  have hg : Continuous (fun t => WithLp.toLp 2 fun j =>
      testVelocity (fun i => Domain.dx j (X i)) t) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => testVelocity_continuous _)
  have hv : Continuous (testJet X) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp ((testVelocity_continuous X).prodMk hg)
  exact hv.subtype_mk _

theorem testPath_support : HasCompactSupport (testPath X hx) ∧ tsupport (testPath X hx) ⊆ Ioo a b := by
  let K := ⋃ i, Prod.fst '' tsupport (X i)
  have hk : IsCompact K := isCompact_iUnion fun i =>
    (X i).hasCompactSupport.isCompact.image continuous_fst
  have hs : tsupport (testPath X hx) ⊆ K := by
    apply closure_minimal _ hk.isClosed
    intro t ht
    by_contra h
    apply ht
    apply D.VEmbed_injective
    rw [map_zero, testPath_value]
    apply Lp.ext
    refine (testVelocity_ae X t).trans (EventuallyEq.trans (Eventually.of_forall ?_) (Lp.coeFn_zero _ _ _).symm)
    intro x
    ext i
    exact image_eq_zero_of_notMem_tsupport (f := X i) (x := (t,x)) fun hi =>
      h (mem_iUnion.mpr ⟨i, (t,x), hi, rfl⟩)
  refine ⟨hk.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans ?_⟩
  intro t ht
  obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.mp ht
  exact ((X i).tsupport_subset hz).1

end
end NavierStokes.Pressure
