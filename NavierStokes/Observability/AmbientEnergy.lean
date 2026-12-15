module

public import NavierStokes.Observability.AmbientJet
public import NavierStokes.Stokes.TransportComponent
public import NavierStokes.Linear.Restriction
import Mathlib.Tactic.FunProp

/-!
# Identification of time-slice energy with the Sobolev graph norm

Only the continuous V-valued solution is used for the uniform-in-time
bound. In particular, higher Sobolev energies may blow up at endpoints.
-/

@[expose] public section

open Set MeasureTheory Filter InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace NavierStokes.Observability.Heat

variable {d : ℕ} {D : Domain d}

open Linear Domain

variable [NeZero d] {B : Background d} {w : ℝ → D.VGraph} {l t M : ℝ}
    {x : Point d} {y : D.VGraph} {e : D.Path} {J : Jets D}

omit [NeZero d] in
theorem smooth_h1_energy {v : D.ScalarH1} {f : Point d → ℝ}
    (hf : ContDiff ℝ ∞ f) (hv : ⇑v.val.fst =ᵐ[D.bulk] f) :
    (∫ x, ‖gradient f x‖^2 + (f x)^2 ∂D.bulk) = ‖v‖^2 := by
  obtain ⟨z,hz⟩ := D.exists_smooth_scalar hf
  have hfst : v.val.fst = z.val.fst := Lp.ext (hv.trans hz.2.1.symm)
  have hgrad : D.HasGrad z.val.fst v.val.snd := hfst ▸
    (show D.HasGrad v.val.fst v.val.snd from v.property)
  have hsnd := hgrad.unique hz.hasGrad
  have hi : Integrable (fun x => ‖gradient f x‖^2) D.bulk :=
    integrable_bulk D ((grad_smooth hf).continuous.norm.pow 2)
  have hj : Integrable (fun x => (f x)^2) D.bulk :=
    integrable_bulk D (hf.continuous.pow 2)
  change _ = ‖v.val‖^2
  rw [WithLp.prod_norm_sq_eq_of_L2,hsnd,integral_add hi hj,smooth_gradient_sq hz,
    add_comm,l2_norm_sq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx,Real.norm_eq_abs,sq_abs]

namespace Ambient

variable (F : Ambient D B w l) (hd : d = 2 ∨ d = 3)
    (hw : Linear.Solution (V := D.VGraph) (H := D.Velocity)
      D.massInclusion (B.backward D) 0 l y 0 w e)
    (hJ : J.Represents B w l) (hB : DriftBounds D B l M)

theorem bounded : (F.slab hB hd hw hJ).Bounded := by
  intro i
  have hc := ((D.componentH1L i).continuous.comp (D.vToDirichlet.continuous)).comp_continuousOn
    hw.strong.continuous
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨K^2,fun t ht => ?_⟩
  let v := D.componentH1 i (D.vToDirichlet (w t))
  have he : ⇑v.val.fst =ᵐ[D.bulk] F.u t i := by
    refine (D.componentBulk_ae i (D.massInclusion (w t))).trans ?_
    filter_upwards [F.ae hd hw ht] with x hx using (hx i).symm
  exact (smooth_h1_energy (v := v) ((F.velocity i).slice ht) he).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (hK t (Ioo_subset_Icc_self ht)) 2)

include hd hw in
theorem observed (S : Set (Point d)) (ht : t ∈ Ioo 0 l) :
    velocityObservation D S (F.u t) = ∫ x in S, ‖D.massInclusion (w t) x‖^2 ∂D.bulk := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (F.ae hd hw ht)] with x hx
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [hx,Real.norm_eq_abs,sq_abs]

theorem obs_eq {S : Set (Point d)} (hS : MeasurableSet S) :
    (F.slab hB hd hw hJ).obs S =ᵐ[volume.restrict (Ioc 0 l)] fun t =>
      ‖mask (E := Point d) D.bulk hS (D.massInclusion (w t))‖^2 := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [mask_norm]
  exact F.observed hd hw S ht

theorem mass_eq (κ L : ℝ) :
    (F.slab hB hd hw hJ).mass L (scale κ l) =ᵐ[volume.restrict (Ioc 0 l)]
      weightedMass w κ L l := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have he := F.observed hd hw univ ht
  rw [Measure.restrict_univ,← l2_norm_sq] at he
  simp only [Slab.mass,slab,weightedMass,he]

theorem obs_integrable {S : Set (Point d)} (hS : MeasurableSet S) :
    IntegrableOn ((F.slab hB hd hw hJ).obs S) (Ioc 0 l) := by
  have hc := (mask (E := Point d) D.bulk hS).continuous.comp_continuousOn
    (D.massInclusion.continuous.comp_continuousOn hw.strong.continuous)
  exact ((hc.norm.pow 2).integrableOn_compact isCompact_Icc).mono_set
    Ioc_subset_Icc_self |>.congr (F.obs_eq hd hw hJ hB hS).symm

end Ambient

end NavierStokes.Observability.Heat
