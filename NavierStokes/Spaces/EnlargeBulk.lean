module

public import NavierStokes.Spaces.EnlargeDomain
public import NavierStokes.Spaces.ZeroExtend
public import NavierStokes.Spaces.AreaAnnihilator

/-! # Restriction and extension by zero between two fluid domains -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NavierStokes.Domain.Enlargement

variable {d : ℕ} {D : Domain d} {Γ : Set (Point d)} (h : D.Enlargement Γ)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {μ ν : Measure (Point d)}

def shrinkLinear (hle : ν ≤ μ) : Lp E 2 μ →ₗ[ℝ] Lp E 2 ν where
  toFun f := ((Lp.memLp f).mono_measure hle).toLp _
  map_add' f g := by
    apply Lp.ext
    refine ((Lp.memLp (f+g)).mono_measure hle).coeFn_toLp.trans ?_
    filter_upwards [(Lp.coeFn_add f g).filter_mono (ae_mono hle),
      ((Lp.memLp f).mono_measure hle).coeFn_toLp, ((Lp.memLp g).mono_measure hle).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp f).mono_measure hle).toLp _)
        (((Lp.memLp g).mono_measure hle).toLp _)] with x hx hf hg ha
    simp only [hx,ha,Pi.add_apply,hf,hg]
  map_smul' c f := by
    apply Lp.ext
    refine ((Lp.memLp (c • f)).mono_measure hle).coeFn_toLp.trans ?_
    filter_upwards [(Lp.coeFn_smul c f).filter_mono (ae_mono hle),
      ((Lp.memLp f).mono_measure hle).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp f).mono_measure hle).toLp _)] with x hx hf ha
    simp only [hx,ha,Pi.smul_apply,hf,RingHom.id_apply]

theorem shrinkLinear_norm (hle : ν ≤ μ) (f : Lp E 2 μ) :
    ‖shrinkLinear hle f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure hle).toLp _‖ ≤ _
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).ne (eLpNorm_mono_measure _ hle)

theorem bulk_le : D.bulk ≤ h.G.bulk := Measure.restrict_mono h.sub le_rfl

def restrict : h.G.Bulk E →L[ℝ] D.Bulk E :=
  (shrinkLinear h.bulk_le).mkContinuous 1 fun u => by
    rw [one_mul]
    exact shrinkLinear_norm _ u

theorem restrict_ae (u : h.G.Bulk E) : ⇑(h.restrict u) =ᵐ[D.bulk] ⇑u :=
  ((Lp.memLp u).mono_measure h.bulk_le).coeFn_toLp

theorem restrict_norm (u : h.G.Bulk E) : ‖h.restrict u‖ ≤ ‖u‖ :=
  shrinkLinear_norm h.bulk_le u

def extend : D.Bulk E →ₗᵢ[ℝ] h.G.Bulk E where
  toLinearMap := (shrinkLinear Measure.restrict_le_self).comp D.zeroExtend.toLinearMap
  norm_map' u := by
    let v : h.G.Bulk E := shrinkLinear Measure.restrict_le_self (D.zeroExtend u)
    have hv : ⇑v =ᵐ[h.G.bulk] D.carrier.indicator u :=
      ((Lp.memLp (D.zeroExtend u)).mono_measure Measure.restrict_le_self).coeFn_toLp.trans
        (ae_restrict_of_ae (D.zeroExtend_ae u))
    have he : h.G.zeroExtend v = D.zeroExtend u := by
      apply Lp.ext
      refine (h.G.zeroExtend_ae_eq hv ?_).trans (D.zeroExtend_ae u).symm
      intro x hx
      exact indicator_of_notMem (fun h' => hx (h.sub h')) _
    change ‖v‖ = _
    rw [← h.G.zeroExtend.norm_map v,he,D.zeroExtend.norm_map]

theorem extend_ae (u : D.Bulk E) :
    ⇑(h.extend u) =ᵐ[h.G.bulk] D.carrier.indicator u :=
  ((Lp.memLp (D.zeroExtend u)).mono_measure Measure.restrict_le_self).coeFn_toLp.trans
    (ae_restrict_of_ae (D.zeroExtend_ae u))

theorem extend_ae_eq {u : D.Bulk E} {f : Point d → E} (he : ⇑u =ᵐ[D.bulk] f)
    (hz : ∀ x ∉ D.carrier, f x = 0) : ⇑(h.extend u) =ᵐ[h.G.bulk] f :=
  ((Lp.memLp (D.zeroExtend u)).mono_measure Measure.restrict_le_self).coeFn_toLp.trans
    (ae_restrict_of_ae (D.zeroExtend_ae_eq he hz))

@[simp] theorem restrict_extend (u : D.Bulk E) : h.restrict (h.extend u) = u := by
  apply Lp.ext
  refine (h.restrict_ae _).trans ?_
  filter_upwards [(h.extend_ae u).filter_mono (ae_mono h.bulk_le),
    ae_restrict_mem D.isOpen.measurableSet] with x he hx
  rw [he,indicator_of_mem hx]

theorem indicator_integral (f : Point d → E) :
    (∫ x, D.carrier.indicator f x ∂h.G.bulk) = ∫ x, f x ∂D.bulk := by
  rw [integral_indicator D.isOpen.measurableSet]
  exact congrArg (fun μ => ∫ x, f x ∂μ) (Measure.restrict_restrict_of_subset h.sub)

theorem inner_extend (u : D.Velocity) (v : h.G.Velocity) :
    ⟪v,h.extend u⟫ = ⟪h.restrict v,u⟫ := by
  rw [L2.inner_def,L2.inner_def,← h.indicator_integral (fun x => ⟪h.restrict v x,u x⟫)]
  apply integral_congr_ae
  have hr := (ae_restrict_iff' (μ := h.G.bulk) (s := D.carrier)
    (p := fun x => h.restrict v x = v x) D.isOpen.measurableSet).mp
    (by unfold bulk;rw [Measure.restrict_restrict_of_subset h.sub];exact h.restrict_ae v)
  filter_upwards [hr,h.extend_ae u] with x hrv hu
  rw [hu]
  by_cases hx : x ∈ D.carrier
  · rw [indicator_of_mem hx,indicator_of_mem hx,hrv hx]
  rw [indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_right]

theorem extend_H {u : D.Velocity} (hu : u ∈ D.H) : h.extend u ∈ h.G.H := by
  apply (Gauss.solenoidal_iff h.G _ univ).mpr
  intro φ hs hc ht
  refine Eq.trans ?_ ((h.indicator_integral (fun x => ⟪gradient φ x,u x⟫)).trans
    ((Gauss.solenoidal_iff D _ univ).mp hu φ hs hc ht))
  apply integral_congr_ae
  filter_upwards [h.extend_ae u] with x hx
  by_cases hm : x ∈ D.carrier
  · rw [hx,indicator_of_mem hm,indicator_of_mem hm]
  rw [hx,indicator_of_notMem hm,indicator_of_notMem hm,inner_zero_right]

theorem restrict_divFree {u : h.G.Velocity} (hu : h.G.DivFree u) : D.DivFree (h.restrict u) := by
  apply (Gauss.solenoidal_iff D _ D.carrier).mpr
  intro φ hs hc ht
  refine Eq.trans ?_ ((Gauss.solenoidal_iff h.G _ h.G.carrier).mp hu φ hs hc (ht.trans h.sub))
  refine Eq.trans (integral_congr_ae ?_ : _ = ∫ x, ⟪gradient φ x,u x⟫ ∂D.bulk) ?_
  · filter_upwards [h.restrict_ae u] with x hx
    rw [hx]
  rw [← h.indicator_integral (fun x => ⟪gradient φ x,u x⟫)]
  congr 1
  apply indicator_eq_self.mpr
  intro x hx
  by_contra hn
  apply hx
  simp only [gradient,fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport φ from fun hs => hn (ht hs)),
    map_zero,inner_zero_left]

end NavierStokes.Domain.Enlargement
