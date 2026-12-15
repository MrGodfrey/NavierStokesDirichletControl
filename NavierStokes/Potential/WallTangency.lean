module

public import NavierStokes.Potential.WallJet

/-!
# Tangency in flattened coordinates
-/

@[expose] public section

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x n : Point d}

namespace WallChart

variable (c : D.WallChart x n)

theorem inverse_differential {y : Point d} (hy : y ∈ c.e.source) (w : Point d) :
    fderiv ℝ c.e.symm (c.e y) (fderiv ℝ c.e y w) = w := by
  have he : c.e.symm ∘ c.e =ᶠ[𝓝 y] id := by
    filter_upwards [c.e.open_source.mem_nhds hy] with z hz using c.e.left_inv hz
  have h := he.fderiv_eq (𝕜 := ℝ)
  have hd := (c.smooth.contDiffAt (c.e.open_source.mem_nhds hy)).differentiableAt (by simp)
  have hi := (c.smooth_inv.contDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source hy))).differentiableAt (by simp)
  rw [fderiv_comp y hi hd, fderiv_id] at h
  exact congrArg (fun A : Point d →L[ℝ] Point d => A w) h

def pushed (X : Point d → Point d) (y : Point d) : Point d :=
  fderiv ℝ c.e y (X y)

theorem pushed_smooth {X : Point d → Point d} (hs : ContDiff ℝ ∞ X)
    {y : Point d} (hy : y ∈ c.e.source) : ContDiffAt ℝ ∞ (c.pushed X) y :=
  ((c.smooth.contDiffAt (c.e.open_source.mem_nhds hy)).fderiv_right (by simp)).clm_apply
    hs.contDiffAt

end WallChart

namespace FlatChart

theorem inverse_at_origin (c : D.FlatChart x) :
    HasFDerivAt c.e.symm (ContinuousLinearMap.id ℝ _) 0 := by
  have hi := (c.smooth_inv.contDiffAt
    (c.e.open_target.mem_nhds (c.e.map_source c.center))).differentiableAt (by simp)
  have he : c.e.symm ∘ c.e =ᶠ[𝓝 x] id := by
    filter_upwards [c.e.open_source.mem_nhds c.center] with z hz using c.e.left_inv hz
  have h := (hi.hasFDerivAt.comp x c.derivative).congr_of_eventuallyEq he.symm
  have hder := h.unique (hasFDerivAt_id x)
  rw [ContinuousLinearMap.comp_id] at hder
  rw [← c.origin, ← hder]
  exact hi.hasFDerivAt

/-- A tangent vector based at any wall point of the chart is transported
to a vector parallel to the fixed flat hyperplane. -/
theorem tangent (c : D.FlatChart x) {y v : Point d}
    (hy : y ∈ c.e.source) (hw : y ∈ frontier D.carrier) (hv : ⟪D.normal y, v⟫ = 0) :
    ⟪D.normal x, fderiv ℝ c.e y v⟫ = 0 := by
  obtain ⟨b⟩ := flatChart_exists hw
  let f := fun t : ℝ => b.e.symm (t • v)
  have hf : f 0 = y := by
    simp only [f, zero_smul, ← b.origin, b.e.left_inv b.center]
  have hlin := (hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).smul_const v
  have hib : HasFDerivAt b.e.symm (ContinuousLinearMap.id ℝ _) ((fun t : ℝ => t • v) 0) := by
    simpa using b.inverse_at_origin
  have hdf : HasFDerivAt f _ 0 := hib.comp 0 hlin
  have hs : f 0 ∈ c.e.source := hf.symm ▸ hy
  have hc := (c.smooth.contDiffAt (c.e.open_source.mem_nhds hs)).differentiableAt (by simp)
  let L := innerSL ℝ (D.normal x)
  have h := L.hasFDerivAt.comp 0 (hc.hasFDerivAt.comp 0 hdf)
  have he : L ∘ c.e ∘ f =ᶠ[𝓝 0] fun _ => 0 := by
    have htb : (fun t : ℝ => t • v) 0 ∈ b.e.target := by
      simpa only [zero_smul, b.origin] using b.e.map_source b.center
    filter_upwards [hdf.continuousAt.preimage_mem_nhds (c.e.open_source.mem_nhds hs),
      hlin.continuousAt.preimage_mem_nhds (b.e.open_target.mem_nhds htb)] with t ht ht'
    apply (c.wall _ ht).mp
    apply (b.wall _ (b.e.map_target ht')).mpr
    rw [b.e.right_inv ht', real_inner_smul_right, hv, mul_zero]
  have hzero := h.unique ((hasFDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq he)
  have ht : ⟪D.normal x, fderiv ℝ c.e (f 0) ((1:ℝ) • v)⟫ = 0 :=
    congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) hzero
  rwa [hf, one_smul] at ht

end FlatChart

end NavierStokes.Domain
