module

public import NavierStokes.Remainder.SlowGraph
public import NavierStokes.Linear.WeightedJets
import Mathlib.Tactic.Linarith

/-! # Static work against a solenoidal field tangent to the boundary

A test in the full Dirichlet form domain need not be solenoidal. The
pressure term can be moved onto the L² error by the Green formula. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Harmonic

open Domain

variable {d : ℕ} [NeZero d] {D : Domain d} {A : Point d → Point d}
    {u : D.Velocity}

private theorem tangent_parts_smooth (hA : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (hu : ⇑u =ᵐ[D.bulk] A) (z : D.H10Graph) {w : D.Jet ℝ} {p : Point d → ℝ}
    (hp : D.Represents w p) :
    ⟪w.fst,D.traceDerivs z.val.snd⟫ = ⟪D.vectorize w.snd,u-z.val.fst⟫ := by
  have hg : ⇑(D.vectorize w.snd) =ᵐ[D.bulk] gradient p := by
    filter_upwards [D.vectorize_ae w.snd,ae_all_iff.mpr hp.2.2] with x hx hy
    apply PiLp.ext
    intro i
    rw [hx i,hy i,← inner_gradient_left]
    simp only [axis,EuclideanSpace.inner_single_right,one_mul]
    rfl
  have ha := hA.transport hp.1.contDiffOn
  have hz : (∫ x, p x * ⟪D.normal x,A x⟫ ∂D.surface) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_boundary] with x hx
    rw [ht _ hx,mul_zero,Pi.zero_apply]
  rw [hz] at ha
  have h0 : ⟪D.vectorize w.snd,u⟫ = 0 := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans ((mul_eq_zero.mp ha.symm).resolve_left
      (NNReal.coe_ne_zero.mpr (Area.surfaceScale_pos d).ne'))
    filter_upwards [hu,hg] with x hx hy
    rw [hx,hy,inner_gradient_left]
  rw [inner_sub_right,h0,zero_sub,eq_neg_iff_add_eq_zero,L2.inner_def,L2.inner_def]
  refine Eq.trans ?_ (D.h10Graph_ibp z hp.1)
  congr 1
  · apply integral_congr_ae
    filter_upwards [hp.2.1] with x hx
    rw [hx,Real.inner_apply,mul_comm]
  · apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx]

theorem tangent_parts (hA : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (hu : ⇑u =ᵐ[D.bulk] A) (z : D.H10Graph)
    {p : D.Bulk ℝ} {g : D.Derivs ℝ} (hp : D.HasGrad p g) :
    ⟪p,D.traceDerivs z.val.snd⟫ = ⟪D.vectorize g,u-z.val.fst⟫ := by
  let s : Set (D.Jet ℝ) := {w | ⟪w.fst,D.traceDerivs z.val.snd⟫ =
    ⟪D.vectorize w.snd,u-z.val.fst⟫}
  have hs : IsClosed s := by
    unfold s
    apply isClosed_eq <;> fun_prop
  have hd : (D.smoothJets ℝ : Set (D.Jet ℝ)) ⊆ s := by
    rintro w ⟨p,hp,_⟩
    exact tangent_parts_smooth hA ht hu z hp
  exact closure_minimal hd hs (show WithLp.toLp 2 (p,g) ∈ closure (D.smoothJets ℝ :
    Set (D.Jet ℝ)) from hp.smooth_density)

variable (D) in
def pressureDerivs : D.Velocity →L[ℝ] D.Derivs ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => D.Bulk ℝ)).symm.toContinuousLinearMap ∘L
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (⟨[i],by simp⟩ : High.Words d 1))
    ∘L (D.sobolev 1).subtypeL ∘L Linear.Jets.liftP D

private theorem pressure_grad (f : D.Velocity) :
    D.HasGrad (D.stokesSolve f).2 (pressureDerivs D f) := by
  intro i
  apply (High.deriv_ofL2_iff i _ _).mp
  rw [← Linear.Jets.liftP_embed]
  exact (D.sobolev_word 1 (Linear.Jets.liftP D f) ⟨[i],by simp⟩).symm

variable (D) in
def workResidual : D.Velocity →L[ℝ] D.Velocity :=
  ContinuousLinearMap.id ℝ _ - D.vectorize ∘L pressureDerivs D ∘L
    (ContinuousLinearMap.id ℝ _ - D.VEmbed ∘L D.VAdjoint)

theorem tangent_bound (hA : D.SmoothSolenoidal A)
    (ht : ∀ x ∈ frontier D.carrier, ⟪D.normal x,A x⟫ = 0)
    (hu : ⇑u =ᵐ[D.bulk] A) (z : D.H10Graph) (q : D.Velocity) :
    ⟪q,u⟫ ≤ ‖workResidual D‖ * ‖q‖ * ‖u-z.val.fst‖ +
      ‖D.VAdjoint q‖ * (‖z.val.fst‖+‖z.val.snd‖) := by
  have he := D.stokesSolve_weak (q - D.VEmbed (D.VAdjoint q)) z
  rw [Strong.shifted_load,tangent_parts hA ht hu z (pressure_grad _),inner_sub_left] at he
  have hid : ⟪q,u⟫ = ⟪workResidual D q,u-z.val.fst⟫ +
      (⟪D.VEmbed (D.VAdjoint q),z.val.fst⟫ + ⟪(D.VAdjoint q).val.snd,z.val.snd⟫) := by
    unfold workResidual
    simp only [sub_apply,ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply,inner_sub_left]
    rw [inner_sub_right q]
    change ⟪(D.VAdjoint q).val.snd,z.val.snd⟫ - _ = _ at he
    linarith only [he]
  rw [hid,mul_add]
  refine add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((workResidual D).le_opNorm q) (norm_nonneg _))) (add_le_add ?_ ?_)
  · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (D.VEmbed_norm_le _) (norm_nonneg _))
  · exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (WithLp.norm_snd_le D.Velocity (D.VAdjoint q).val) (norm_nonneg _))

end NavierStokes.Harmonic
