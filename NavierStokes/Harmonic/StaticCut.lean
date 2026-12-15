module

public import NavierStokes.Remainder.DecayFlux
public import NavierStokes.Remainder.SlowGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exponential cutoff at the boundary in the full Dirichlet form domain -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Harmonic

open Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {A : Point d → Point d}
    {u : D.Velocity} {B δ : ℝ}

private theorem dirichlet_rep (hW : ContDiff ℝ ∞ A) (hz : EqOn A 0 (frontier D.carrier)) :
    ∃ v : D.H10Graph, D.Represents v.val A := by
  let u := (D.continuous_mem_bulk hW.continuous).toLp _
  have he : ⇑u =ᵐ[D.bulk] A := (D.continuous_mem_bulk hW.continuous).coeFn_toLp
  obtain ⟨a,ht,ha⟩ := trace_of_closed_smooth hW.contDiffOn he.symm
  have ha' : a = 0 := by
    apply Lp.ext
    exact ha.trans (EventuallyEq.trans (D.ae_boundary.mono fun _ hx => hz hx)
      (Lp.coeFn_zero (Point d) 2 D.surface).symm)
  rw [ha'] at ht
  obtain ⟨g,hg,hc⟩ := ht.h10
  have hm (i : Fin d) := D.continuous_mem_bulk
    ((hW.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis i)))
  let G : D.Derivs (Point d) := WithLp.toLp 2 fun i => (hm i).toLp _
  have h : D.Represents (WithLp.toLp 2 (u,G)) A := ⟨hW,he,fun i => (hm i).coeFn_toLp⟩
  refine ⟨⟨WithLp.toLp 2 (u,g),hc⟩,?_⟩
  change D.Represents (WithLp.toLp 2 (u,g)) A
  rwa [hg.unique h.hasGrad]

omit [NeZero d] in
private theorem weight_unit (F : D.Defining) (hδ : 0 < δ) {x} (hx : x ∈ D.carrier) :
    F.weight δ⁻¹ x ∈ Ioc 0 1 :=
  ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (inv_nonneg.mpr hδ.le)) (F.pos x hx).le)⟩

private theorem weight_bound (F : D.Defining) :
    ∃ V C : ℝ, 0 ≤ V ∧ 0 ≤ C ∧ ∀ {δ B L : ℝ}, 0 < δ → 0 ≤ B → 0 ≤ L →
      ∀ u : D.Velocity, (∀ᵐ x ∂D.bulk, ‖u x‖ ≤ B + L * F.weight δ⁻¹ x) →
        ‖u‖ ≤ B*V + L*(C*Real.sqrt δ) := by
  obtain ⟨M,hM,h⟩ := F.integral_weight
  have hm := D.continuous_mem_bulk (continuous_const (y := (1:ℝ)))
  let q := hm.toLp _
  refine ⟨‖q‖,Real.sqrt M,norm_nonneg _,Real.sqrt_nonneg _,?_⟩
  intro δ B L hδ hB hL u hu
  have he := D.continuous_mem_bulk (F.weight_smooth δ⁻¹).continuous
  let w := he.toLp _
  have hw : ‖w‖ ≤ Real.sqrt M * Real.sqrt δ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [l2_norm_sq,mul_pow,Real.sq_sqrt hM,Real.sq_sqrt hδ.le]
    have hi : Integrable (F.weight δ⁻¹) D.bulk :=
      ((F.weight_smooth δ⁻¹).continuous.continuousOn.integrableOn_compact
        D.compact_closure).mono_set subset_closure
    refine le_trans ?_ (show (∫ x, F.weight δ⁻¹ x ∂D.bulk) ≤ M*δ by
      rw [mul_comm,← inv_mul_le_iff₀ hδ]; exact h _ (by positivity))
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) hi
    filter_upwards [he.coeFn_toLp,ae_restrict_mem D.isOpen.measurableSet] with x hx hx'
    have hxw := weight_unit F hδ hx'
    change w x = _ at hx
    rw [hx,Real.norm_eq_abs,sq_abs,sq]
    exact mul_le_of_le_one_right hxw.1.le hxw.2
  have hm' : ⇑q =ᵐ[D.bulk] fun _ => (1:ℝ) := hm.coeFn_toLp
  have hw' : ⇑w =ᵐ[D.bulk] F.weight δ⁻¹ := he.coeFn_toLp
  have hle : ‖u‖ ≤ ‖B • q + L • w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hu,hm',hw',Lp.coeFn_add (B • q) (L • w),Lp.coeFn_smul B q,
      Lp.coeFn_smul L w] with x hx hq hw ha hb hl
    rw [ha,Pi.add_apply,hb,hl,Pi.smul_apply,Pi.smul_apply,hq,hw,
      smul_eq_mul,smul_eq_mul,mul_one,Real.norm_eq_abs]
    exact hx.trans (le_abs_self _)
  refine (hle.trans (norm_add_le _ _)).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hB,Real.norm_of_nonneg hL]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hL)

private def cut (F : D.Defining) (δ : ℝ) (A : Point d → Point d) :=
  fun x => (1 - F.weight δ⁻¹ x) • A x

omit [NeZero d] in
private theorem cut_deriv (F : D.Defining) (hδ : 0 < δ)
    (hA : ContDiff ℝ ∞ A) {x : Point d} (hx : x ∈ D.carrier)
    (ha : ‖A x‖ ≤ B) (i : Fin d) (hd : ‖fderiv ℝ A x (axis i)‖ ≤ B)
    {L : ℝ} (hL : ‖fderiv ℝ F.f x‖ ≤ L) :
    ‖fderiv ℝ (cut F δ A) x (axis i)‖ ≤ B + δ⁻¹*L*B*F.weight δ⁻¹ x := by
  have he := (F.weight_smooth δ⁻¹).differentiable (by simp) x
  have hf := F.smooth.differentiable (by simp) x
  have hw := weight_unit F hδ hx
  have hg : ‖fderiv ℝ F.f x (axis i)‖ ≤ L := by
    refine ((fderiv ℝ F.f x).le_opNorm _).trans ?_
    rwa [axis_norm,mul_one]
  have hc : ‖1 - F.weight δ⁻¹ x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hw.2)]
    exact sub_le_self _ hw.1.le
  unfold cut
  rw [fderiv_fun_smul (show DifferentiableAt ℝ (fun x => 1 - F.weight δ⁻¹ x) x from (differentiableAt_const _).sub he) (hA.differentiable (by simp) x),
    fderiv_fun_sub (differentiableAt_const _) he,fderiv_fun_const,Pi.zero_apply,zero_sub,
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,neg_apply]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hd
  · rw [norm_smul,norm_neg]
    unfold Defining.weight
    rw [fderiv_exp (hf.const_mul (-δ⁻¹)),fderiv_const_mul hf,smul_apply,smul_apply,
      norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg (inv_nonneg.mpr hδ.le),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hδ.le)) (Real.exp_pos _).le)
      ha (norm_nonneg _) (by have := (norm_nonneg _).trans hL; positivity)).trans_eq ?_
    ring

theorem cutoff (D : Domain d) :
    ∃ C Y : ℝ, 0 ≤ C ∧ 0 ≤ Y ∧ ∀ {δ B : ℝ}, δ ∈ Ioc 0 1 → 0 ≤ B →
      ∀ {A : Point d → Point d}, ContDiff ℝ ∞ A →
      (∀ x ∈ D.carrier, ‖A x‖ ≤ B) →
      (∀ x ∈ D.carrier, ∀ i, ‖fderiv ℝ A x (axis i)‖ ≤ B) →
      ∀ {u : D.Velocity}, ⇑u =ᵐ[D.bulk] A → ∃ z : D.H10Graph,
        ‖u - z.val.fst‖ ≤ C*B*Real.sqrt δ ∧
        ‖z.val.fst‖ + ‖z.val.snd‖ ≤ Y*B*Real.sqrt δ*δ⁻¹ := by
  obtain ⟨F⟩ := D.defining_exists
  obtain ⟨V,C,hV,hC,h⟩ := weight_bound F
  obtain ⟨L,hL⟩ := D.compact_closure.exists_bound_of_continuousOn
    (F.smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨C,V+Real.sqrt d*(V+|L| * C),hC,by positivity,?_⟩
  intro δ B hδ hB A hA ha hd u hu
  have hpos := hδ.1
  have hs : ContDiff ℝ ∞ (cut F δ A) :=
    (contDiff_const.sub (F.weight_smooth δ⁻¹)).smul hA
  obtain ⟨z,hz⟩ := dirichlet_rep (D := D) hs (by
    intro x hx
    simp [cut,Defining.weight,F.wall x hx])
  have hh : 1 ≤ Real.sqrt δ*δ⁻¹ := by
    rw [← div_eq_mul_inv,one_le_div hpos]
    exact Real.le_sqrt_of_sq_le (by nlinarith only [hδ.1,hδ.2])
  have hf : ‖z.val.fst‖ ≤ B*V := by
    refine (h hpos hB (le_refl 0) z.val.fst ?_).trans_eq (by ring)
    filter_upwards [hz.2.1,ae_restrict_mem D.isOpen.measurableSet] with x hx hx'
    rw [hx,cut,norm_smul,zero_mul,add_zero]
    have hw := weight_unit F hpos hx'
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hw.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hw.1.le)).trans (ha x hx')
  have hg (i : Fin d) : ‖z.val.snd i‖ ≤ (V+|L| * C)*B*Real.sqrt δ*δ⁻¹ := by
    refine (h hpos hB (show 0 ≤ δ⁻¹ * |L| * B by positivity) (z.val.snd i) ?_).trans ?_
    · filter_upwards [hz.2.2 i,ae_restrict_mem D.isOpen.measurableSet] with x hx hx'
      rw [hx]
      exact cut_deriv F hpos hA hx' (ha x hx') i (hd x hx' i)
        ((hL _ (subset_closure hx')).trans (le_abs_self _))
    · linarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hB hV)]
  refine ⟨z,?_,?_⟩
  · refine (h hpos (le_refl 0) hB _ ?_).trans_eq (by ring)
    filter_upwards [Lp.coeFn_sub u z.val.fst,hu,hz.2.1,ae_restrict_mem D.isOpen.measurableSet] with x hx hx₁ hz₁ hm
    rw [hx,Pi.sub_apply,hx₁,hz₁,cut,sub_smul,one_smul,sub_sub_cancel,norm_smul,zero_add]
    rw [Real.norm_of_nonneg (weight_unit F hpos hm).1.le,mul_comm]
    exact mul_le_mul_of_nonneg_right (ha x hm) (weight_unit F hpos hm).1.le
  · let M := (V+|L| * C)*B*Real.sqrt δ*δ⁻¹
    have hM : 0 ≤ M := by unfold M; positivity
    have hG : ‖z.val.snd‖ ≤ Real.sqrt d * M := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [PiLp.norm_sq_eq_of_L2,mul_pow,Real.sq_sqrt (by positivity)]
      exact (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hg i) 2)).trans_eq
        (by simp [M])
    unfold M at hG
    linarith only [hG,hf,mul_le_mul_of_nonneg_left hh (mul_nonneg hB hV)]

end NavierStokes.Harmonic
