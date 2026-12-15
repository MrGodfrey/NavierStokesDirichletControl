module

public import NavierStokes.Pressure.LiftWeak
public import NavierStokes.Control.RampWall
import Mathlib.Tactic.Ring

/-!
# Integrability of the unrestricted graph equation

Use Hölder in time with exponents two, two and infinity for the three
factors of convection. Both L² factors come from the full gradient graph.
-/

@[expose] public section

namespace NavierStokes.Pressure
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff RealInnerProductSpace

variable {d : ℕ} {D : Domain d} {a b : ℝ}

theorem liftPair_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g : ℝ → E} (hf : MemLp f 2 (timeMeasure a b)) (hg : MemLp g 2 (timeMeasure a b)) :
    Integrable (fun t => ⟪f t,g t⟫) (timeMeasure a b) := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp _) (hg.toLp _)).congr ?_
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with t ht ht'
  rw [ht,ht']

theorem trilinear_time_integrable {E G K : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup K] [NormedSpace ℝ K] (B : E →L[ℝ] G →L[ℝ] K →L[ℝ] ℝ)
    (C : ℝ) (hB : ∀ x y z, ‖B x y z‖ ≤ C * ‖x‖ * ‖y‖ * ‖z‖)
    {f : ℝ → E} {g : ℝ → G} {k : ℝ → K} (hf : MemLp f 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hk : MemLp k ⊤ (timeMeasure a b)) :
    Integrable (fun t => B (f t) (g t) (k t)) (timeMeasure a b) := by
  have hc : Continuous (fun p : (E × G) × K => B p.1.1 p.1.2 p.2) :=
    (B.continuous₂.comp continuous_fst).clm_apply continuous_snd
  have hm := hc.comp_aestronglyMeasurable
    ((hf.aestronglyMeasurable.prodMk hg.aestronglyMeasurable).prodMk hk.aestronglyMeasurable)
  have hfg : MemLp (fun t => ‖f t‖ * ‖g t‖) 1 (timeMeasure a b) :=
    memLp_one_iff_integrable.mpr (hf.norm.integrable_mul hg.norm)
  have hi : Integrable (fun t => ‖k t‖ * (‖f t‖ * ‖g t‖)) (timeMeasure a b) :=
    memLp_one_iff_integrable.mp (hk.norm.smul hfg)
  refine (hi.const_mul C).mono' hm (ae_of_all _ fun t => ?_)
  exact (hB (f t) (g t) (k t)).trans_eq (by ring)

theorem mixed_time_integrable {f : ℝ → D.VelocityFour} {g : ℝ → D.Derivs (Point d)}
    {k : ℝ → D.VelocityFour} (hf : MemLp f 2 (timeMeasure a b))
    (hg : MemLp g 2 (timeMeasure a b)) (hk : MemLp k ⊤ (timeMeasure a b)) :
    Integrable (fun t => D.mixedTrilinear (f t) (g t) (k t)) (timeMeasure a b) :=
  trilinear_time_integrable D.mixedTrilinear d
    (fun x y z => (Real.norm_eq_abs _).trans_le (D.mixedTrilinear_le x y z)) hf hg hk

variable {q : ℝ → D.gradientGraph (Point d)} {φ : ℝ → D.VGraph}

theorem full_value_memLp (hq : MemLp q 2 (timeMeasure a b)) :
    MemLp (fun t => (q t).val.fst) 2 (timeMeasure a b) :=
  ((WithLp.fstL 2 ℝ D.Velocity (D.Derivs (Point d))).comp
    (D.gradientGraph (Point d)).subtypeL).comp_memLp' hq

theorem full_grad_memLp (hq : MemLp q 2 (timeMeasure a b)) :
    MemLp (fun t => (q t).val.snd) 2 (timeMeasure a b) :=
  ((WithLp.sndL 2 ℝ D.Velocity (D.Derivs (Point d))).comp
    (D.gradientGraph (Point d)).subtypeL).comp_memLp' hq

theorem fullRate_integrable (hd : d = 2 ∨ d = 3) (hq : MemLp q 2 (timeMeasure a b))
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => fullRate hd (q t) (φ t)) (timeMeasure a b) := by
  have h₁ : MemLp (fun t => (φ t).val.snd) 2 (timeMeasure a b) :=
    full_grad_memLp (D.toH1Graph.comp_memLp' (Domain.continuous_time_mem_two hφ _ _))
  have h₂ := full_grad_memLp hq
  exact (liftPair_integrable h₁ h₂).add
    (mixed_time_integrable ((D.fourEmbed (Point d) hd).comp_memLp' hq) h₂
      ((D.VEmbedFour hd).comp_memLp' (hφ.memLp_top_of_hasCompactSupport hc _)))

theorem fullWeak_integrable (hd : d = 2 ∨ d = 3) (hq : MemLp q 2 (timeMeasure a b))
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Integrable (fun t => -⟪D.VEmbed (deriv φ t), (q t).val.fst⟫ + fullRate hd (q t) (φ t))
      (timeMeasure a b) := by
  have h₁ := D.VEmbed.comp_memLp' (Domain.continuous_time_mem_two
    (hφ.continuous_deriv (by simp)) a b)
  exact (liftPair_integrable h₁ (full_value_memLp hq)).neg.add
    (fullRate_integrable hd hq hφ.continuous hc)

theorem liftGraph_add_memLp (w : D.VGraph) (y : D.gradientGraph (Point d)) (h : ℝ)
    {z : ℝ → D.VGraph} (hz : MemLp z 2 (timeMeasure a b)) :
    MemLp (D.liftGraph_add w y h z) 2 (timeMeasure a b) :=
  (D.toH1Graph.comp_memLp' hz).add (Domain.continuous_time_mem_two (D.continuous_liftGraph w y h) a b)

end
end NavierStokes.Pressure
