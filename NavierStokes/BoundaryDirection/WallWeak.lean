module

public import NavierStokes.BoundaryDirection.WallRate
public import NavierStokes.BoundaryDirection.TestingStep
public import NavierStokes.Control.MixedWall
public import NavierStokes.Iteration.Rule
import Mathlib.Tactic.Abel

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section
namespace NavierStokes.Linear.Boundary

open Domain Strong BoundaryDirection Pressure Stress NormalWave
open Remainder (bodyJet bodyJet_rep)
variable {d : ℕ} [NeZero d] {D : Domain d} {a b t h S J T : ℝ}
  {G : Background d} {z : D.gradientGraph (Point d)} {v e : D.Path}
  {P : ℝ → Point d → ℝ} {K Γ : Set (Point d)} {x : D.VGraph} {m : ℕ}


def NormalStep.total (L : NormalStep D G a h x K m J T) := bodyJet D G + L.z

omit [NeZero d] in
theorem NormalStep.total_continuous (L : NormalStep D G a h x K m J T) :
    ContinuousOn L.total (Icc a (a+h)) :=
  (Remainder.bodyJet_continuous D G).continuousOn.add L.strong.continuous

omit [NeZero d] in
theorem NormalStep.total_value (L : NormalStep D G a h x K m J T)
    (hv : ∀ t ∈ Icc a (a+h), ⇑(v t) =ᵐ[D.bulk] G.slice t)
    (ht : t ∈ Icc a (a+h)) :
    D.H1Embed (L.total t) = (v+D.H1Embed ∘ L.z) t := by
  have he : D.H1Embed (bodyJet D G t) = v t :=
    Lp.ext ((bodyJet_rep D G t).2.1.trans (hv t ht).symm)
  rw [total,Pi.add_apply,map_add,he]
  rfl

theorem NormalStep.total_div (L : NormalStep D G a h x K m J T)
    (hG : D.SmoothSolenoidal (G.slice t)) :
    D.DivFree (D.H1Embed (L.total t)) := by
  rw [total,Pi.add_apply,map_add]
  exact (D.solenoidal _).add_mem (Remainder.divFree_smooth hG (bodyJet_rep D G t).2.1) (L.div t)

set_option maxHeartbeats 450000 in
theorem NormalStep.weak (L : NormalStep D G a h x K m J T) (hd : d=2 ∨ d=3)
    (hh : 0 < h) (hG : ∀ t ∈ Icc a (a+h), D.SmoothSolenoidal (G.slice t))
    (hp : ContDiff ℝ ∞ P.uncurry)
    (he : ∀ t ∈ Icc a (a+h), ∀ x ∈ D.carrier, D.pointNS G.slice P t x = 0) :
    FullWeak hd L.total a (a+h) := by
  intro φ hφ _ hs
  let U := D.H1Embed ∘ L.total
  let V := D.VEmbed ∘ φ
  have hab := le_add_of_nonneg_right (a := a) hh.le
  have hA : ContDiff ℝ 1 (D.H1Embed ∘ bodyJet D G) := by
    rw [body_value,← show D.vectorSobolevEmbed 0 ∘ bodySobolev D G.smooth 0 =
      bodySlice D G.smooth.continuous from funext (bodySobolev_apply D G.smooth 0)]
    exact (D.vectorSobolevEmbed 0).contDiff.comp ((bodySobolev_smooth D G.smooth 0).of_le
      (by simp))
  have hU : AbsolutelyContinuousOnInterval U a (a+h) := by
    have h' : U = D.H1Embed ∘ bodyJet D G + D.H1Embed ∘ L.z := by
      ext1 t
      simp [U,total]
    rw [h']
    exact hA.contDiffOn.absolutelyContinuousOnInterval.add L.strong.ac
  have hV : ContDiff ℝ 1 V := D.VEmbed.contDiff.comp (hφ.of_le (by simp))
  have hInt := (Energy.ac_inner_paths hV.contDiffOn.absolutelyContinuousOnInterval hU).integral_deriv_eq_sub
  have h₁ : V a = 0 := by
    rw [show V a = D.VEmbed (φ a) from rfl,image_eq_zero_of_notMem_tsupport
      (fun hm => (hs hm).1.false),map_zero]
  have h₂ : V (a+h) = 0 := by
    rw [show V (a+h) = D.VEmbed (φ (a+h)) from rfl,image_eq_zero_of_notMem_tsupport
      (fun hm => (hs hm).2.false),map_zero]
  rw [intervalIntegral.integral_of_le hab,Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
    h₁,h₂,inner_zero_left,inner_zero_left,sub_zero] at hInt
  change (∫ t, deriv (fun r => ⟪V r,U r⟫) t ∂timeMeasure a (a+h)) = 0 at hInt
  rw [← neg_zero,← hInt,← integral_neg]
  apply integral_congr_ae
  filter_upwards [L.strong.derivative,L.nonlinear.equation,ae_restrict_mem measurableSet_Ioo]
    with t ht hm hmem
  obtain ⟨c,hc,hq⟩ := hm
  have hu : HasDerivAt U (bodyRate D G t + L.e t) t := by
    have h' : U = bodySlice D G.smooth.continuous + D.H1Embed ∘ L.z := by
      rw [← body_value]
      ext1 t
      simp [U,total]
    rw [h']
    exact (Remainder.body_derivative D G t).add ht
  have hv : HasDerivAt V (D.VEmbed (deriv φ t)) t :=
    D.VEmbed.hasFDerivAt.comp_hasDerivAt t ((hφ.differentiable (by simp) t).hasDerivAt)
  have ht' := Ioo_subset_Icc_self hmem
  rw [(hv.inner ℝ hu).deriv,show L.total t = bodyJet D G t + L.z t from rfl,
    exact_rate hd (hG t ht') hp (he t ht') (L.div t) hc hq]
  change -⟪D.VEmbed (deriv φ t),U t⟫ + -⟪V t,bodyRate D G t+L.e t⟫ = _
  abel

end NavierStokes.Linear.Boundary
