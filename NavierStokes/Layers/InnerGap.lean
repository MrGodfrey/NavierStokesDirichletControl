module

public import NavierStokes.Layers.SmallSupported

/-! # Smooth division of a wall defect by signed depth

The divided difference has an exact integral formula and is smooth through
the boundary. Repetition replaces a Taylor expansion with remainder and keeps
the separated amplitudes in the same class.
-/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace NavierStokes.Domain.TubeWidth

variable {d : ℕ} {D : Domain d} (T : D.TubeWidth) {x : Point d}

theorem core_wall (hx : x ∈ frontier D.carrier) : x ∈ T.core :=
  T.to_core (T.wall_subset hx) (by rw [T.depth_wall hx,abs_zero]; exact (half_pos T.pos).le)

theorem base_exists :
    ∃ y : Point d → Point d, ContDiff ℝ ∞ y ∧ ∀ x ∈ T.core, y =ᶠ[𝓝 x] T.foot := by
  obtain ⟨w,V,hw,_,hs,_,ho,hv,he⟩ := smooth_plateau T.core_compact T.isOpen_tube T.core_subset
  refine ⟨fun x => w x • T.foot x,contDiff_iff_contDiffAt.mpr ?_,fun x hx => ?_⟩
  · intro x
    by_cases h : x ∈ T.tube
    · exact hw.contDiffAt.smul (T.foot_smooth h)
    apply (contDiffAt_const (c := (0 : Point d))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport w).isOpen_compl.eventually_mem
      (show x ∉ tsupport w from fun k => h (hs k))] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]
  · filter_upwards [ho.eventually_mem (hv hx)] with y hy
    simp [he y hy]

def base := Classical.choose T.base_exists

theorem base_smooth : ContDiff ℝ ∞ T.base := (Classical.choose_spec T.base_exists).1

theorem base_eq (hx : x ∈ T.core) : T.base =ᶠ[𝓝 x] T.foot :=
  (Classical.choose_spec T.base_exists).2 _ hx

def director (x : Point d) := -D.normalExtension (T.base x)

theorem director_smooth : ContDiff ℝ ∞ T.director :=
  (D.normalExtension_smooth.comp T.base_smooth).neg

theorem director_eq (hx : x ∈ T.core) : T.director =ᶠ[𝓝 x] T.inward :=
  (T.base_eq hx).mono fun _ h => by rw [director,inward,h]

theorem director_wall (hx : x ∈ frontier D.carrier) : T.director x = -D.normal x :=
  (T.director_eq (T.core_wall hx)).self_of_nhds.trans (T.inward_wall hx)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : ℝ → Point d → E}

theorem space_smooth (hA : ContDiff ℝ ∞ A.uncurry) :
    ContDiff ℝ ∞ (fun p : ℝ × Point d => fderiv ℝ (A p.1) p.2) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun p : ℝ × Point d => A p.1)) :=
    hA.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  exact h.fderiv contDiff_snd (by simp)

def gap (A : ℝ → Point d → E) (t : ℝ) (x : Point d) :=
  ∫ r in (0:ℝ)..1, fderiv ℝ (A t) (T.base x + r • (x - T.base x)) (T.director x)

theorem gap_smooth (hA : ContDiff ℝ ∞ A.uncurry) : ContDiff ℝ ∞ (T.gap A).uncurry := by
  let F (p : ℝ × Point d) (r : ℝ) :=
    fderiv ℝ (A p.1) (T.base p.2 + r • (p.2 - T.base p.2)) (T.director p.2)
  have h : ContDiff ℝ ∞ F.uncurry := by
    have hx : ContDiff ℝ ∞ (fun p : (ℝ × Point d) × ℝ => p.1.2) :=
      contDiff_snd.comp contDiff_fst
    have hy := T.base_smooth.comp hx
    exact ((space_smooth hA).comp ((contDiff_fst.comp contDiff_fst).prodMk
      (hy.add (contDiff_snd.smul (hx.sub hy))))).clm_apply (T.director_smooth.comp hx)
  change ContDiff ℝ ∞ (fun p => ∫ r in (0:ℝ)..1, F p r)
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  exact ContDiff.parametric_integral (f := F) isCompact_Icc Ioc_subset_Icc_self
    measure_Ioc_lt_top.ne h

theorem gap_support : tsupport (T.gap A) ⊆ tsupport A := by
  apply closure_mono
  intro t ht
  contrapose ht
  have h : A t = 0 := not_not.mp ht
  exact not_not.mpr (by funext x; simp [gap,h])

variable [CompleteSpace E]

theorem gap_wall (A : ℝ → Point d → E) (t : ℝ) (hx : x ∈ frontier D.carrier) :
    T.gap A t x = fderiv ℝ (A t) x (T.inward x) := by
  simp [gap,(T.base_eq (T.core_wall hx)).self_of_nhds,
    (T.director_eq (T.core_wall hx)).self_of_nhds,T.foot_wall hx]

theorem gap_eq (hA : ContDiff ℝ ∞ A.uncurry) (t : ℝ) (hx : x ∈ T.core) :
    A t x - A t (T.foot x) = T.depth x • T.gap A t x := by
  let g (r : ℝ) := T.base x + r • (x - T.base x)
  let f (r : ℝ) := fderiv ℝ (A t) (g r) (T.director x)
  have ha : ContDiff ℝ ∞ (A t) := hA.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have he : x - T.base x = T.depth x • T.director x := by
    rw [(T.base_eq hx).self_of_nhds,(T.director_eq hx).self_of_nhds,sub_eq_iff_eq_add',
      T.reconstruct (T.core_subset hx)]
  have hd (r : ℝ) : HasDerivAt (A t ∘ g) (T.depth x • f r) r := by
    have hg : HasDerivAt g (x - T.base x) r := by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const (x - T.base x)).const_add (T.base x)
    have h := (ha.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r hg
    rwa [he,map_smul] at h
  have hc : Continuous f := by
    have hfd := (ha.fderiv_right (m := ∞) (by simp)).continuous
    exact (hfd.comp (show Continuous g by unfold g; fun_prop)).clm_apply continuous_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun r _ => hd r) (continuous_const.smul hc |>.intervalIntegrable _ _)
  rw [intervalIntegral.integral_smul,Function.comp_apply,Function.comp_apply,
    show g 1 = x by simp [g], show g 0 = T.foot x by simp [g,(T.base_eq hx).self_of_nhds]] at h
  exact h.symm

end NavierStokes.Domain.TubeWidth
