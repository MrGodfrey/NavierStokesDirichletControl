module

public import NavierStokes.Spaces.VGraph

/-!
# Extension by zero and translations of interior smooth jets
-/

@[expose] public section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {E : Type*} [NormedAddCommGroup E]

/-- L² classes on the entire Euclidean space. -/
abbrev Ambient (d : ℕ) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (volume : Measure (Point d))

theorem indicator_memLp (u : D.Bulk E) : MemLp (D.carrier.indicator u) 2 volume :=
  (memLp_indicator_iff_restrict D.isOpen.measurableSet.nullMeasurableSet).mpr (Lp.memLp u)

variable [NormedSpace ℝ E]

/-- Extending by zero is an isometry at the level of L² classes. -/
def zeroExtend : D.Bulk E →ₗᵢ[ℝ] Ambient d E where
  toFun u := (D.indicator_memLp u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (D.indicator_memLp (u + v)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq D.isOpen.measurableSet).mp
      (Lp.coeFn_add u v)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    exact ((Filter.EventuallyEq.of_eq (D.carrier.indicator_add u v)).trans
      ((D.indicator_memLp u).coeFn_toLp.add (D.indicator_memLp v).coeFn_toLp).symm)
  map_smul' c u := by
    apply Lp.ext
    refine (D.indicator_memLp (c • u)).coeFn_toLp.trans ?_
    refine ((ae_eq_restrict_iff_indicator_ae_eq D.isOpen.measurableSet).mp
      (Lp.coeFn_smul c u)).trans ?_
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_smul c _).symm
    exact (Filter.EventuallyEq.of_eq (D.carrier.indicator_const_smul c u)).trans
      ((D.indicator_memLp u).coeFn_toLp.fun_comp (c • ·)).symm
  norm_map' u := by
    change ‖(D.indicator_memLp u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict
      D.isOpen.measurableSet.nullMeasurableSet, Lp.norm_def]

theorem zeroExtend_ae (u : D.Bulk E) :
    ⇑(D.zeroExtend u) =ᵐ[volume] D.carrier.indicator u :=
  (D.indicator_memLp u).coeFn_toLp

theorem zeroExtend_ae_eq {u : D.Bulk E} {f : Point d → E} (hu : ⇑u =ᵐ[D.bulk] f)
    (hf : ∀ x ∉ D.carrier, f x = 0) : ⇑(D.zeroExtend u) =ᵐ[volume] f := by
  refine (D.zeroExtend_ae u).trans
    (((ae_eq_restrict_iff_indicator_ae_eq D.isOpen.measurableSet).mp hu).trans ?_)
  exact Filter.EventuallyEq.of_eq (indicator_eq_self.2 fun x hx => by
    by_contra hn
    exact hx (hf x hn))

/-- The spatial shift sends `u(x)` to `u(x + h)`. -/
def shift (h : Point d) : Ambient d E →ₗᵢ[ℝ] Ambient d E :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (measurePreserving_add_right volume h)

theorem shift_ae (h : Point d) (u : Ambient d E) :
    ⇑(shift h u) =ᵐ[volume] (fun x => u (x + h)) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

theorem shift_ae_eq (h : Point d) {u : Ambient d E} {f : Point d → E}
    (hu : ⇑u =ᵐ[volume] f) : ⇑(shift h u) =ᵐ[volume] (fun x => f (x + h)) :=
  (shift_ae h u).trans ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae hu)

@[simp] theorem shift_zero (u : Ambient d E) : shift (0 : Point d) u = u := by
  apply Lp.ext
  simpa only [add_zero] using shift_ae 0 u

theorem shift_integrable (h : Point d) {u : Ambient d E} (hu : Integrable u) :
    Integrable (shift h u) :=
  ((measurePreserving_add_right volume h).integrable_comp hu.aestronglyMeasurable).mpr hu
    |>.congr (shift_ae h u).symm

theorem sum_axis (h : Point d) : ∑ i, h i • axis i = h := by
  ext j
  simp [WithLp.ofLp_sum, Finset.sum_apply, axis, EuclideanSpace.single, Pi.single_apply]

/-- Contract a tuple of derivatives against a direction and extend by zero. -/
def extendedDirection (g : D.Derivs E) (h : Point d) : Ambient d E :=
  ∑ i, h i • D.zeroExtend (g i)

theorem extendedDirection_norm (g : D.Derivs E) (h : Point d) :
    ‖D.extendedDirection g h‖ ≤ ‖h‖ * ‖g‖ := by
  unfold extendedDirection
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul, LinearIsometry.norm_map]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, PiLp.norm_sq_eq_of_L2 _ h, PiLp.norm_sq_eq_of_L2 _ g]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖h i‖) (fun i => ‖g i‖)

theorem extendedDirection_ae {z : D.Jet E} {f : Point d → E}
    (hz : D.Represents z f) (hs : tsupport f ⊆ D.carrier) (h : Point d) :
    ⇑(D.extendedDirection z.snd h) =ᵐ[volume] (fun x => fderiv ℝ f x h) := by
  have he (i : Fin d) : ⇑(h i • D.zeroExtend (z.snd i)) =ᵐ[volume]
      (fun x => h i • fderiv ℝ f x (axis i)) := by
    have hg := D.zeroExtend_ae_eq (hz.2.2 i) (fun x hx => by
      rw [fderiv_of_notMem_tsupport ℝ (show x ∉ tsupport f from fun h => hx (hs h))]
      rfl)
    exact (Lp.coeFn_smul _ _).trans (hg.fun_comp (h i • ·))
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => h i • D.zeroExtend (z.snd i))).trans ?_
  filter_upwards [Filter.eventually_all.mpr he] with x hx
  rw [Finset.sum_apply]
  calc
    _ = ∑ i, h i • fderiv ℝ f x (axis i) := Finset.sum_congr rfl fun i _ => hx i
    _ = fderiv ℝ f x h := by
      conv_rhs => rw [← sum_axis h, map_sum]
      simp only [map_smul]

end NavierStokes.Domain
