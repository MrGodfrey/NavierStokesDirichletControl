module

public import NavierStokes.Spaces.GeneralRellichFlow
public import NavierStokes.Spaces.ExtensionProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior approximation of unrestricted Sobolev jets

For each tolerance choose one inward displacement and one smooth cutoff.
The resulting linear operator has zero-trace image and controls the full
bulk norm, up to that tolerance times the graph energy.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter
open scoped Topology ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem Represents.value_sq {z : D.Jet E} {f : Point d → E} (hf : D.Represents z f) :
    ‖z.fst‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂D.bulk := by
  rw [l2_norm_sq]
  exact integral_congr_ae (hf.2.1.fun_comp (fun x => ‖x‖^2))

theorem InwardFlow.interior_bound (F : D.InwardFlow) {C δ : ℝ} (hc : 0 ≤ C)
    (hC : ∀ x, ‖F.W x‖ ≤ C) (hδ : 0 < δ) (ht : ∀ t ∈ Ioc 0 δ, F.Good t)
    {z : D.Jet E} {f : Point d → E} (hf : D.Represents z f) :
    ‖z.fst‖^2 ≤ (∫ x, ‖f (F.phi δ x)‖^2 ∂D.bulk) + (C * δ * 2) * ‖z‖^2 := by
  let A := fun (t : ℝ) (x : Point d) => traceEnergy f (F.phi t x)
  have ha : Continuous (Function.uncurry A) := (traceEnergy_cont hf.1).comp F.phi_continuous
  have hi : Integrable (Function.uncurry A) ((volume.restrict (Ioc 0 δ)).prod D.bulk) := by
    rw [bulk, Measure.prod_restrict]
    exact (ha.continuousOn.integrableOn_compact (isCompact_Icc.prod D.compact_closure)).mono_set
      (prod_mono Ioc_subset_Icc_self subset_closure)
  have he (t : ℝ) (h : t ∈ Ioc 0 δ) : (∫ x, A t x ∂D.bulk) ≤ 2 * ‖z‖^2 :=
    (F.integral_pull_le (ht t h) (traceEnergy_cont hf.1) (traceEnergy_nonneg f)).trans
      (mul_le_mul_of_nonneg_left hf.energy_le (by norm_num))
  have hi' : IntegrableOn (fun _ : ℝ => (2:ℝ) * ‖z‖^2) (Ioc 0 δ) := integrable_const _
  have hb := setIntegral_mono_on hi.integral_prod_left hi' measurableSet_Ioc he
  simp only [Function.uncurry_apply_pair] at hb
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hδ.le, sub_zero, smul_eq_mul,
    integral_integral_swap (f := A) hi] at hb
  have h₁ : Integrable (fun x => ‖f x‖^2) D.bulk :=
    ((hf.1.continuous.norm.pow 2).continuousOn.integrableOn_compact D.compact_closure).mono_set
      subset_closure
  have h₂ : Integrable (fun x => ‖f (F.phi δ x)‖^2) D.bulk :=
    (((hf.1.continuous.comp (F.phi_smooth δ).continuous).norm.pow 2).continuousOn.integrableOn_compact
      D.compact_closure).mono_set subset_closure
  have h₃ : Integrable (fun x => ∫ t in Ioc 0 δ, A t x) D.bulk := hi.integral_prod_right
  have h₄ := integral_mono h₁ (h₂.add (h₃.const_mul C)) (F.line_norm_le hf.1 hC hδ.le)
  simp only [Pi.add_apply] at h₄
  rw [integral_add h₂ (h₃.const_mul C), integral_const_mul] at h₄
  rw [hf.value_sq]
  exact h₄.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hb hc).trans_eq (by ring)))

theorem InwardFlow.cutoff (F : D.InwardFlow) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Multiplier d E E, ∀ z ∈ D.smoothJets E, A.jet D z ∈ D.compactJets E ∧
      ‖z.fst‖^2 ≤ 2 * ‖(A.jet D z).fst‖^2 + ε * ‖z‖^2 := by
  obtain ⟨C,hC⟩ := F.compact.exists_bound_of_continuous F.smooth.continuous
  have hc := (norm_nonneg _).trans (hC 0)
  obtain ⟨b,hb,H⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp F.eventually_good
  obtain ⟨a,ha,ha'⟩ := exists_pos_mul_lt hε (2 * C)
  let δ := min a (b/2)
  have hδ : 0 < δ := lt_min ha (half_pos hb)
  have ht : ∀ t ∈ Ioc 0 δ, F.Good t := fun t h =>
    H ⟨h.1,h.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hb))⟩
  have hk := D.compact_closure.image (F.phi_smooth δ).continuous
  obtain ⟨χ,V,hχ,hχc,hχs,_,_,hV,hχV⟩ :=
    smooth_plateau hk D.isOpen (ht δ ⟨hδ,le_rfl⟩).1.image_subset
  let B : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let A : Multiplier d E E := ⟨B ∘ χ,B.contDiff.comp hχ,hχc.comp_left (map_zero B)⟩
  refine ⟨A,?_⟩
  rintro z ⟨f,hf,_⟩
  let g := fun x => A.val x (f x)
  have hg : D.Represents (A.jet D z) g := A.represents hf
  have hs : tsupport g ⊆ tsupport χ :=
    closure_mono fun x hx h => hx (by change χ x • f x = 0; rw [show χ x = 0 from h,zero_smul])
  refine ⟨⟨g,hg,hχc.mono (fun x hx h => hx (by
    change χ x • f x = 0
    rw [show χ x = 0 from h,zero_smul])),hs.trans hχs⟩,?_⟩
  refine (F.interior_bound hc hC hδ ht hf).trans (add_le_add ?_ ?_)
  · have he : (∫ x, ‖f (F.phi δ x)‖^2 ∂D.bulk) = ∫ x, ‖g (F.phi δ x)‖^2 ∂D.bulk := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with x hx
      have h₁ : g (F.phi δ x) = f (F.phi δ x) := by
        change χ (F.phi δ x) • f (F.phi δ x) = _
        rw [hχV _ (hV ⟨x,subset_closure hx,rfl⟩),one_smul]
      rw [h₁]
    rw [he,hg.value_sq]
    exact F.integral_pull_le (ht δ ⟨hδ,le_rfl⟩)
      (hg.1.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [show C * δ * 2 = 2*C*δ by ring]
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans ha'.le

end
end NavierStokes.Domain
