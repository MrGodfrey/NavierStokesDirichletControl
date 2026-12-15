module

public import NavierStokes.Potential.WallTransport

/-!
# Smooth wall-preserving motions with prescribed tangent derivative

One positive parameter radius works throughout an open neighborhood
of the marked point. The motion is a genuine translation in the chart.
-/

@[expose] public section

open Set Filter Metric
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain

variable {d : ℕ} {D : Domain d} {x n : Point d}

theorem WallChart.parameter_derivative (c : D.WallChart x n) (M : D.WallMotion)
    (h : ∀ᶠ p in 𝓝 (0 : Point d), c.e (M.phi p x) = c.e x + wallProjection n p) :
    fderiv ℝ (fun p => M.phi p x) 0 = wallProjection n := by
  let f := fun p => M.phi p x
  have hf : ContDiff ℝ ∞ f := M.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hdx : HasFDerivAt c.e (ContinuousLinearMap.id ℝ _) (f 0) := by
    rw [show f 0 = x from M.zero x]
    exact c.derivative
  have hA : HasFDerivAt (c.e ∘ f) (wallProjection n) 0 :=
    ((wallProjection n).hasFDerivAt.const_add (c.e x)).congr_of_eventuallyEq h
  exact (hdx.comp 0 (hf.differentiable (by simp) 0).hasFDerivAt).unique hA

/-- The same construction gives both a local formula and the exact first
variation, with a positive determinant everywhere on the ambient space. -/
theorem WallChart.local_motion (c : D.WallChart x n) :
    ∃ (M : D.WallMotion) (U : Set (Point d)) (δ : ℝ),
      IsOpen U ∧ x ∈ U ∧ U ⊆ c.e.source ∧ 0 < δ ∧
      fderiv ℝ (fun p => M.phi p x) 0 = wallProjection n ∧
      ∀ p, ‖p‖ < δ →
        Function.Bijective (M.phi p) ∧ ContDiff ℝ ∞ (Function.invFun (M.phi p)) ∧
        (∀ y, 0 < (fderiv ℝ (M.phi p) y).det) ∧ BijOn (M.phi p) D.carrier D.carrier ∧
        ∀ y ∈ U, c.e y + wallProjection n p ∈ c.e.target ∧
          M.phi p y = c.e.symm (c.e y + wallProjection n p) := by
  obtain ⟨M, he⟩ := c.transport
  obtain ⟨P, hp, W, hw, h⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨U, hU, hUo, hx⟩ := _root_.mem_nhds_iff.mp (inter_mem hw (c.e.open_source.mem_nhds c.center))
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hp M.regular)
  refine ⟨M, U, δ, hUo, hx, fun _ hy => (hU hy).2, hδ, c.parameter_derivative M ?_, ?_⟩
  · filter_upwards [hp] with p hmem
    have hj : c.e x + wallProjection n p ∈ c.e.target ∧
        M.phi p x = c.e.symm (c.e x + wallProjection n p) :=
      h (show (p,x) ∈ P ×ˢ W from ⟨hmem, mem_of_mem_nhds hw⟩)
    rw [hj.2, c.e.right_inv hj.1]
  · intro p hnorm
    obtain ⟨hP, hb, hi, hd, hD⟩ := hsub (mem_ball_zero_iff.mpr hnorm)
    refine ⟨hb, hi, hd, hD, fun y hy => ?_⟩
    exact h (show (p,y) ∈ P ×ˢ W from ⟨hP, (hU hy).1⟩)

theorem wallChart_exists (D : Domain d) (x : Point d) (hx : x ∈ closure D.carrier) :
    ∃ n : Point d, Nonempty (D.WallChart x n) := by
  by_cases hi : x ∈ D.carrier
  · exact ⟨0, ⟨interiorWallChart hi⟩⟩
  have hw : x ∈ frontier D.carrier := by
    rw [D.isOpen.frontier_eq]
    exact ⟨hx, hi⟩
  obtain ⟨c⟩ := flatChart_exists hw
  exact ⟨D.normal x, ⟨c.toWallChart hw⟩⟩

/-- Full variation at interior points, and the tangent projection at wall points. -/
theorem wallMotion_exists (D : Domain d) (x : Point d) (hx : x ∈ closure D.carrier) :
    ∃ (M : D.WallMotion) (n : Point d), (n = 0 ∨ ‖n‖ = 1) ∧
      ∀ v, fderiv ℝ (fun p => M.phi p x) 0 v = v - ⟪n,v⟫ • n := by
  obtain ⟨n, ⟨c⟩⟩ := D.wallChart_exists x hx
  obtain ⟨M, _, _, _, _, _, _, he, _⟩ := c.local_motion
  exact ⟨M, n, c.unit, fun v => by rw [he, wallProjection_apply]⟩

end NavierStokes.Domain
