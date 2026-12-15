module

public import NavierStokes.Pressure.LiftGraph
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Skew symmetry with a single zero-trace field

Only the product of the two smooth approximating fields needs support
in the fluid interior. Approximate the zero-trace factor by interior
jets and the other by unrestricted smooth jets, using the full L⁴
embedding to pass to the limit for the latter.
-/

@[expose] public section

namespace NavierStokes.Domain
noncomputable section

open Set MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace

variable {d : ℕ} (D : Domain d)

theorem mixedTrilinear_skew_compact_smooth {u : D.Velocity} (hu : D.DivFree u)
    {a b c : D.VelocityFour} (ha : ⇑a =ᵐ[D.bulk] ⇑u)
    {v w : D.Jet (Point d)} (hv : v ∈ D.compactJets (Point d)) (hw : w ∈ D.smoothJets (Point d))
    (hb : ⇑b =ᵐ[D.bulk] ⇑v.fst) (hc : ⇑c =ᵐ[D.bulk] ⇑w.fst) :
    D.mixedTrilinear a v.snd c = -D.mixedTrilinear a w.snd b := by
  obtain ⟨f, hf, hfc, hfs⟩ := hv
  obtain ⟨g, hg, _⟩ := hw
  let φ := fun x => ⟪f x, g x⟫
  have hs : Function.support φ ⊆ Function.support f := by
    intro x hx hfx
    exact hx (by simp [φ, hfx])
  have he := D.divFree_test hu (hf.1.inner ℝ hg.1) (hfc.mono hs)
    ((closure_mono hs).trans hfs)
  let F := fun i x => a x i * ⟪v.snd i x, c x⟫
  let G := fun i x => a x i * ⟪w.snd i x, b x⟫
  have hF (i : Fin d) : Integrable (F i) D.bulk := D.convection_integrable i a (v.snd i) c
  have hG (i : Fin d) : Integrable (G i) D.bulk := D.convection_integrable i a (w.snd i) b
  rw [eq_neg_iff_add_eq_zero, D.mixedTrilinear_apply, D.mixedTrilinear_apply,
    ← Finset.sum_add_distrib]
  calc
    _ = ∑ i, ∫ x, F i x + G i x ∂D.bulk :=
      Finset.sum_congr rfl (fun i _ => (integral_add (hF i) (hG i)).symm)
    _ = ∫ x, ∑ i, (F i x + G i x) ∂D.bulk :=
      (integral_finsetSum Finset.univ (fun i _ => (hF i).add (hG i))).symm
    _ = 0 := by
      refine Eq.trans (integral_congr_ae ?_) he
      filter_upwards [ha, hb.trans hf.2.1, hc.trans hg.2.1,
        eventually_all.mpr hf.2.2, eventually_all.mpr hg.2.2] with x hua hvb hwc hv' hw'
      rw [inner_gradient_left]
      conv_rhs => rw [← sum_axis (u x), map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F, G]
      rw [hua, hvb, hwc, hv' i, hw' i, map_smul, smul_eq_mul,
        fderiv_inner_apply ℝ (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x),
        ← mul_add, add_comm, real_inner_comm (f x)]

theorem smoothJets_four_approx (hd : d = 2 ∨ d = 3) (w : D.gradientGraph (Point d)) :
    ∃ q : ℕ → D.gradientGraph (Point d), (∀ n, (q n).val ∈ D.smoothJets (Point d)) ∧
      Tendsto (fun n => (q n).val.snd) atTop (𝓝 w.val.snd) ∧
      Tendsto (fun n => D.fourEmbed (Point d) hd (q n)) atTop (𝓝 (D.fourEmbed (Point d) hd w)) := by
  have : NeZero d := ⟨by rcases hd with rfl | rfl <;> simp⟩
  have hw : w.val ∈ closure (D.smoothJets (Point d) : Set (D.Jet (Point d))) := by
    rw [D.closure_smoothJets]
    exact w.property
  obtain ⟨f,hf,ht⟩ := mem_closure_iff_seq_limit.mp hw
  have hg (n : ℕ) : f n ∈ D.gradientGraph (Point d) := by
    obtain ⟨_,hr,_⟩ := hf n
    exact hr.hasGrad
  let q := fun n => (⟨f n, hg n⟩ : D.gradientGraph (Point d))
  have hq : Tendsto q atTop (𝓝 w) := tendsto_subtype_rng.mpr ht
  exact ⟨q, hf, ((WithLp.continuous_snd _ _ _).tendsto w.val).comp ht,
    ((D.fourEmbed (Point d) hd).continuous.tendsto w).comp hq⟩

theorem mixedTrilinear_skew_full (hd : d = 2 ∨ d = 3)
    {u : D.Velocity} (hu : D.DivFree u) {a : D.VelocityFour} (ha : ⇑a =ᵐ[D.bulk] ⇑u)
    (v : D.VGraph) (w : D.gradientGraph (Point d)) :
    D.mixedTrilinear a v.val.snd (D.fourEmbed (Point d) hd w) =
      -D.mixedTrilinear a w.val.snd (D.VEmbedFour hd v) := by
  obtain ⟨y, B, hy, hB, ty, tB⟩ := D.compactJets_four_approx hd
    (z := v.val) v.property.1.2 (D.VEmbedFour_ae hd v)
  obtain ⟨q, hq, tq, tC⟩ := D.smoothJets_four_approx hd w
  apply tendsto_nhds_unique (D.mixedTrilinear_tendsto a ty tC)
  exact (D.mixedTrilinear_tendsto a tq tB).neg.congr' (Eventually.of_forall fun n =>
    (D.mixedTrilinear_skew_compact_smooth hu ha (hy n) (hq n) (hB n) (fourEmbed_ae hd (q n))).symm)

end
end NavierStokes.Domain
