module

public import NavierStokes.Potential.RungeGradient

/-! # Classical Laplace equation of the localized Runge potentials -/

@[expose] public section

open Set Filter MeasureTheory Topology
open scoped Distributions ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} [NeZero d] (D : Domain d)

theorem neumann_tower_sum {f : D.Bulk ℝ} {g : List (Fin d) → D.Bulk ℝ}
    (hg : D.GradTower g) (he : g [] = (D.neumann f).val.fst) :
    ∑ i, g [i,i] = D.centered f := by
  apply D.toDistribution_injective
  ext φ
  rw [map_sum, sum_apply, ← D.neumann_distribution, ← he, testLaplace, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h₁ : Distribution.lineDerivCLM (axis i) (D.toDistribution (g [])) =
      D.toDistribution (g [i]) := hg [] i
  have h₂ : Distribution.lineDerivCLM (axis i) (D.toDistribution (g [i])) =
      D.toDistribution (g [i,i]) := hg [i] i
  rw [← h₂, ← h₁, Distribution.lineDerivCLM_apply, Distribution.lineDerivCLM_apply, neg_neg]
  rfl

theorem neumann_classical_sum {f : D.Bulk ℝ} {g : List (Fin d) → D.Bulk ℝ}
    (hg : D.GradTower g) (he : g [] = (D.neumann f).val.fst) {F : Point d → ℝ}
    (hc : ContinuousOn F (closure D.carrier)) (ha : ⇑(D.centered f) =ᵐ[D.bulk] F)
    {x : Point d} (hx : x ∈ closure D.carrier) : ∑ i, D.highRep (g [i,i]) x = F x := by
  let G := fun y => ∑ i, D.highRep (g [i,i]) y
  have hG : ContinuousOn G (closure D.carrier) :=
    continuousOn_finsetSum _ fun i _ => hg.highRep_continuousOn _
  have hb : G =ᵐ[D.bulk] D.centered f := by
    rw [← D.neumann_tower_sum hg he]
    refine EventuallyEq.trans ?_ (Lp.coeFn_finsetSum Finset.univ (fun i => g [i,i])).symm
    filter_upwards [eventually_all.mpr (fun i => hg.highRep_ae [i,i])] with y hy
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hy i
  have hx' : x ∈ closure D.carrier ∩ univ := ⟨hx,mem_univ _⟩
  exact (highRep_eq isOpen_univ (hG.mono inter_subset_left)
    (hb.mono fun _ h _ => h) hx').symm.trans
    (highRep_eq isOpen_univ (hc.mono inter_subset_left) (ha.symm.mono fun _ h _ => h) hx')

/-- Laplacian evaluated using the one-sided jets on the closed domain. -/
def laplaceWithin (F : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ i, fderivWithin ℝ (fun y => fderivWithin ℝ F (closure D.carrier) y (axis i))
    (closure D.carrier) x (axis i)

theorem testPotential_laplaceWithin (φ : 𝓓(D.region, ℝ)) (hz : (∫ y, φ y) = 0)
    {x : Point d} (hx : x ∈ closure D.carrier) :
    D.laplaceWithin (D.testPotential φ) x = φ x := by
  obtain ⟨g,he,hg⟩ := D.neumann_all φ.contDiff (D.testScalar_ae φ)
  have ha : ⇑(D.centered (D.testScalar φ)) =ᵐ[D.bulk] φ := by
    rw [D.centered_eq ((D.testScalar_mass φ).trans hz)]
    exact D.testScalar_ae φ
  rw [← D.neumann_classical_sum hg he φ.continuous.continuousOn ha hx, laplaceWithin,
    testPotential, ← he]
  apply Finset.sum_congr rfl
  intro i _
  have hi : EqOn (fun y => fderivWithin ℝ (D.highRep (g [])) (closure D.carrier) y (axis i))
      (D.highRep (g [i])) (closure D.carrier) := fun _ hy => hg.highRep_axis [] hy i
  rw [fderivWithin_congr' hi hx, hg.highRep_axis _ hx]

theorem testPotential_laplace (φ : 𝓓(D.region, ℝ)) (hz : (∫ y, φ y) = 0)
    {x : Point d} (hx : x ∈ D.carrier) :
    ∑ i, fderiv ℝ (fun y => fderiv ℝ (D.testPotential φ) y (axis i)) x (axis i) = φ x := by
  rw [← D.testPotential_laplaceWithin φ hz (subset_closure hx), laplaceWithin]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (fun y => fderiv ℝ (D.testPotential φ) y (axis i)) =ᶠ[𝓝 x]
      fun y => fderivWithin ℝ (D.testPotential φ) (closure D.carrier) y (axis i) := by
    filter_upwards [D.isOpen.mem_nhds hx] with y hy
    rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hy) subset_closure)]
  rw [fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure),
    hi.fderiv_eq]

def testVelocity (φ : 𝓓(D.region, ℝ)) : Point d → Point d :=
  gradientWithin (D.testPotential φ) (closure D.carrier)

theorem testVelocity_eq (φ : 𝓓(D.region, ℝ)) {x : Point d} (hx : x ∈ D.carrier) :
    D.testVelocity φ x = gradient (D.testPotential φ) x := by
  rw [testVelocity, gradientWithin, gradient,
    fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen.mem_nhds hx) subset_closure)]

theorem testVelocity_smooth (φ : 𝓓(D.region, ℝ)) :
    ContDiffOn ℝ ∞ (D.testVelocity φ) (closure D.carrier) := by
  exact (InnerProductSpace.toDual ℝ (Point d)).symm.contDiff.comp_contDiffOn
    ((D.testPotential_smooth φ).1.fderivWithin D.uniqueDiffOn_closure (by simp))

end NavierStokes.Domain
