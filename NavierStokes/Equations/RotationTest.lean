module

public import NavierStokes.Equations.RotationJet

/-! Pullback of cylinder tests, spatial Laplacian and pressure. -/

@[expose] public section

open Set MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff

namespace NavierStokes

noncomputable section

variable {d : ℕ} {D E : Domain d} {R : Point d ≃ₗᵢ[ℝ] Point d}

namespace Turns

variable (h : Turns D E R)

open TopologicalSpace Domain

def cylinderMap (R : Point d ≃ₗᵢ[ℝ] Point d) : SpaceTime d ≃ₗᵢ[ℝ] SpaceTime d where
  toLinearEquiv := (LinearEquiv.refl ℝ ℝ).prodCongr R.toLinearEquiv
  norm_map' x := by
    change ‖(x.1,R x.2)‖ = ‖x‖
    rw [Prod.norm_def,Prod.norm_def,R.norm_map]

def support (R : Point d ≃ₗᵢ[ℝ] Point d) (K : Compacts (SpaceTime d)) :
    Compacts (SpaceTime d) :=
  ⟨(cylinderMap R) ⁻¹' (K : Set (SpaceTime d)),
    (cylinderMap R).toHomeomorph.isCompact_preimage.mpr K.isCompact⟩

def pullCompact (R : Point d ≃ₗᵢ[ℝ] Point d) (K : Compacts (SpaceTime d)) :
    𝓓_{K}(SpaceTime d, ℝ) →L[ℝ] 𝓓_{support R K}(SpaceTime d, ℝ) :=
  ContDiffMapSupportedIn.mkCLM ℝ (fun φ => φ ∘ cylinderMap R)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun φ => φ.contDiff.comp (cylinderMap R).contDiff)
    (fun φ _ hz => φ.zero_on_compl hz)
    (by
      intro i _
      refine ⟨{i},1,zero_le_one,?_⟩
      intro φ z _
      rw [(cylinderMap R).norm_iteratedFDeriv_comp_right,one_mul]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_singleton_self i)))

variable {a b : ℝ}

include h in
theorem cylinder {z : SpaceTime d} (hz : cylinderMap R z ∈ E.cylinder a b) :
    z ∈ D.cylinder a b := by
  change z.1 ∈ Ioo a b ∧ R z.2 ∈ E.carrier at hz
  exact ⟨hz.1,by rw [h.symm.carrier]; exact hz.2⟩

def pull : E.Test a b →L[ℝ] D.Test a b :=
  TestFunction.limitCLM ℝ
    (fun φ => ⟨φ ∘ cylinderMap R, φ.contDiff.comp (cylinderMap R).contDiff,
      φ.hasCompactSupport.comp_homeomorph (cylinderMap R).toHomeomorph, by
        change tsupport (φ ∘ (cylinderMap R).toHomeomorph) ⊆ _
        rw [tsupport_comp_eq_preimage]
        exact fun _ hz => h.cylinder (φ.tsupport_subset hz)⟩)
    (fun K hK => TestFunction.ofSupportedInCLM ℝ
      (K := support R K) (fun _ hz => h.cylinder (hK hz)) ∘L pullCompact R K)
    (fun _ _ _ => TestFunction.ext fun _ => rfl)

theorem pull_apply (φ : E.Test a b) (z : SpaceTime d) :
    h.pull φ z = φ (cylinderMap R z) := rfl

theorem pull_deriv (φ : E.Test a b) (z v : SpaceTime d) :
    fderiv ℝ ⇑(h.pull φ) z v = fderiv ℝ ⇑φ (cylinderMap R z) (cylinderMap R v) := by
  change fderiv ℝ (φ ∘ cylinderMap R) z v = _
  rw [((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z
    (cylinderMap R).hasFDerivAt).fderiv]
  rfl

theorem pull_dt (φ : E.Test a b) : h.pull (dt φ) = dt (h.pull φ) := by
  apply TestFunction.ext
  intro z
  rw [pull_apply,dt,dt,TestFunction.lineDerivCLM_apply_of_le le_top,
    TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv,
    ((h.pull φ).contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv,pull_deriv]
  change _ = fderiv ℝ ⇑φ _ (1,R 0)
  rw [map_zero]

theorem pull_dx (φ : E.Test a b) (i : Fin d) :
    h.pull (dx i φ) = ∑ j, R (axis j) i • dx j (h.pull φ) := by
  apply TestFunction.ext
  intro z
  rw [pull_apply,dx,TestFunction.lineDerivCLM_apply_of_le le_top,
    (φ.contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]
  have he : cylinderMap R (0,R.symm (axis i)) = (0,axis i) :=
    Prod.ext rfl (R.apply_symm_apply _)
  rw [← he,← pull_deriv]
  have hs : ((0 : ℝ),R.symm (axis i)) =
      ∑ j, R (axis j) i • ((0 : ℝ),axis j) := by
    apply Prod.ext
    · rw [Prod.fst_sum]; simp
    · simp only [Prod.snd_sum,Prod.smul_snd,← transpose R,Domain.sum_axis]
  rw [hs,map_sum,sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  change _ = R (axis j) i • dx j (h.pull φ) z
  rw [dx,TestFunction.lineDerivCLM_apply_of_le le_top,
    ((h.pull φ).contDiff.differentiable (by simp) _).lineDeriv_eq_fderiv]

theorem pull_lap (φ : E.Test a b) : h.pull (lap φ) = lap (h.pull φ) := by
  simp only [lap,map_sum,pull_dx]
  simp only [dx,map_sum,map_smul,Finset.smul_sum]
  exact contract R (fun j k => dx j (dx k (h.pull φ)))

def pressure : D.Pressure a b →L[ℝ] E.Pressure a b :=
  h.pull.precompCompactConvergenceCLM ℝ

theorem pressure_dx (p : D.Pressure a b) (φ : E.Test a b) (i : Fin d) :
    h.pressure p (dx i φ) = ∑ j, R (axis j) i * p (dx j (h.pull φ)) := by
  change p (h.pull (dx i φ)) = _
  rw [pull_dx,map_sum]
  simp [map_smul]

end Turns
end
end NavierStokes
