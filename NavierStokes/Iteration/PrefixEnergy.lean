module

public import NavierStokes.Iteration.Exhaust
import Mathlib.Tactic.Linarith

/-!
# Consistent energy representatives on finite prefixes

Weak gradients are unique. Choosing them pointwise before taking the limit
lets every shorter interval see the same dissipation integrand.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Iteration

variable {d : ℕ} {D : Domain d} {u : D.Path} {f : Force d} {a b r : ℝ} {x : D.Velocity}

def grad (u : D.Path) (t : ℝ) : D.Derivs (Point d) := by
  classical
  exact if h : D.H1 (u t) then h.choose else 0

theorem grad_eq {t : ℝ} {g : D.Derivs (Point d)} (hg : D.HasGrad (u t) g) :
    grad u t = g := by
  have h : D.H1 (u t) := ⟨g,hg⟩
  rw [grad,dite_eq_left h]
  exact Domain.HasGrad.unique h.choose_spec hg

theorem time_grad {g : ℝ → D.Derivs (Point d)} (hg : D.TimeH1 u g a b) :
    D.TimeH1 u (grad u) a b := by
  refine ⟨hg.1,hg.2.1.ae_eq (hg.2.2.mono fun t ht => (grad_eq ht).symm),?_⟩
  filter_upwards [hg.2.2] with t ht
  rwa [grad_eq ht]

theorem energy_grad {g : ℝ → D.Derivs (Point d)} (hg : D.TimeH1 u g a b)
    (hr : a ≤ r) (he : D.EnergyFrom u g f r b) : D.EnergyFrom u (grad u) f r b := by
  intro t ht
  have h : (∫ y in Ioc r t, ‖grad u y‖^2) = ∫ y in Ioc r t, ‖g y‖^2 := by
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply integral_congr_ae
    filter_upwards [(hg.restrict hr ht.2).2.2] with y hy
    rw [grad_eq hy]
  rw [h]
  exact he t ht

theorem canonical_energy (hu : D.LerayHopf x f u a b) :
    D.TimeH1 u (grad u) a b ∧ D.EnergyFrom u (grad u) f a b ∧
      ∀ᵐ r ∂timeMeasure a b, D.EnergyFrom u (grad u) f r b := by
  obtain ⟨g,hg,he,hr⟩ := hu.energy
  refine ⟨time_grad hg,energy_grad hg le_rfl he,?_⟩
  filter_upwards [hr,ae_restrict_mem measurableSet_Ioo] with r hr ht
  exact energy_grad hg ht.1.le hr

theorem work_global (hf : Continuous f) (hu : MemLp u 2 (timeMeasure a b))
    (hm : AEStronglyMeasurable (D.power u f) (timeMeasure a b)) :
    Integrable (D.power u f) (timeMeasure a b) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := a) (b := b) |>.prod D.compact_closure
    ).exists_bound_of_continuousOn hf.continuousOn
  have hfin : IsFiniteMeasure D.bulk := isFiniteMeasure_restrict.mpr D.bounded.measure_lt_top.ne
  have h1 : MemLp (fun _ : Point d => (1 : ℝ)) 2 D.bulk := memLp_const _
  let G := h1.toLp _
  refine ((hu.of_le_mul (c := C * ‖G‖) hm ?_) : MemLp _ 2 _).integrable (by norm_num)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hF : MemLp (fun x => f (t,x)) 2 D.bulk :=
    MemLp.of_bound (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable C
      ((ae_restrict_mem D.isOpen.measurableSet).mono fun x hx =>
        hC (t,x) ⟨Ioo_subset_Icc_self ht,subset_closure hx⟩)
  let F := hF.toLp _
  have hn : ‖F‖ ≤ C * ‖G‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hF.coeFn_toLp,h1.coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet]
      with x h₁ h₂ hx
    simp only [F,G,h₁,h₂,norm_one,mul_one]
    exact hC (t,x) ⟨Ioo_subset_Icc_self ht,subset_closure hx⟩
  have he : D.power u f t = ⟪F,u t⟫ := by
    rw [Domain.power,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [show F x = _ from hx]
  rw [he]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

theorem energy_bound (ha : a ≤ r) (hr : r ≤ b)
    (he : D.EnergyFrom u (grad u) f a r) (hw : Integrable (D.power u f) (timeMeasure a b)) :
    (∫ t in Ioc a r, ‖grad u t‖^2) ≤ ‖u a‖^2 + 2 * ∫ t in Ioo a b, ‖D.power u f t‖ := by
  have hi := he r (right_mem_Icc.mpr ha)
  have hv : (∫ t in Ioc a r, D.power u f t) ≤ ∫ t in Ioo a b, ‖D.power u f t‖ := by
    rw [integral_Ioc_eq_integral_Ioo]
    refine ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm (μ := volume.restrict (Ioo a r)) (D.power u f)))).trans ?_
    exact setIntegral_mono_set hw.norm (ae_of_all _ fun _ => norm_nonneg _)
      (ae_of_all _ fun _ h => Ioo_subset_Ioo le_rfl hr h)
  have hn : 0 ≤ ∫ t in Ioc a r, ‖grad u t‖^2 := integral_nonneg fun _ => sq_nonneg _
  linarith only [hi,hv,hn,sq_nonneg ‖u r‖]

end NavierStokes.Iteration
