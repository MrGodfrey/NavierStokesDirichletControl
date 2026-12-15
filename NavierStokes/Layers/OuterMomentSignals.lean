module

public import NavierStokes.Layers.OuterMomentJet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Actual wall advection and the divergence-determined normal slope -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t θ z : ℝ} {x : Point d}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
  (A : ∀ i, (S.mode i).Ambient)


def carrierModes : FourierSum d (Fin S.count) :=
  cosineModes S.n (fun i => (A i).U) (fun i => (A i).field)

theorem carrier_matches (t θ z : ℝ) :
    S.Matches t θ (fun _ => 1) (fun y => modes (S.carrierModes A) t y z θ) := by
  refine ⟨(S.carrierModes A).eval_smooth t θ,fun y hy => ?_⟩
  simp only [modes,carrierModes,cosineModes,FourierSum.eval,wallSignal,
    fun i => (A i).eq t (frontier_subset_closure hy)]

theorem main_matches (t θ : ℝ) (u : Fin S.count → ℂ) :
    S.Matches t θ u (fun y =>
      ∑ l, wave (S.n l) (u l) θ • T.mainWeight (S.amplitudeLift T l t) y) := by
  have h (i) : ContDiff ℝ ∞ (T.mainWeight (S.amplitudeLift T i t)) :=
    flow_slice (A := fun t => T.mainWeight (S.amplitudeLift T i t))
      (T.mainWeight_family (S.amplitudeLift_smooth T i)) t
  refine ⟨ContDiff.sum fun l _ => (h l).const_smul _,fun y hy => ?_⟩
  simp only [T.mainWeight_wall _ hy,amplitudeLift,T.traceLift_wall _ hy,wallSignal]

theorem front_matches (t z θ : ℝ) :
    S.Matches t θ (fun i => -damp (root (S.n i)) z) (fun y => S.thetaFront T t y z θ) := by
  simpa only [thetaFront,Finset.sum_apply,front,peel,Layers.mode,neg_one_mul] using
    S.main_matches T t θ (fun i => -damp (root (S.n i)) z)

theorem radial_matches (t z θ : ℝ) :
    S.Matches t θ (fun i => wallSlope (S.n i) z) (fun y => S.thetaRadial T t y z θ) := by
  simp only [thetaRadial,Finset.sum_apply,front,fun i => dz_peel (S.positive i) (-1)]
  simpa only [neg_neg,one_mul,peel,Layers.mode,wallSlope] using
    S.main_matches T t θ (fun i => wallSlope (S.n i) z)

theorem front_adv (hx : x ∈ frontier D.carrier) (t z θ : ℝ) (i : Fin d) :
    let a := modes (S.carrierModes A)
    let V := S.thetaFront T
    (TubeWidth.dx a t x z θ (V t x z θ) +
      TubeWidth.dx V t x z θ (a t x z θ + V t x z θ)) i = S.cellAdv t x i z θ := by
  let a := fun y => modes (S.carrierModes A) t y z θ
  let V := fun y => S.thetaFront T t y z θ
  have ha := S.carrier_matches A t θ z
  have hV := S.front_matches T t z θ
  have h : S.Matches t θ (fun l => wallFactor (S.n l) z) (a+V) := by
    have he : (fun l => wallFactor (S.n l) z) =
        (fun _ => (1:ℂ)) + (fun i => -damp (root (S.n i)) z) := by
      funext l
      exact sub_eq_add_neg _ _
    rw [he]
    exact ha.add hV
  have hd : fderiv ℝ a x (V x) + fderiv ℝ V x (a x + V x) =
      fderiv ℝ (a+V) x ((a+V) x) - fderiv ℝ a x (a x) := by
    have h₁ : DifferentiableAt ℝ a x := ha.smooth.differentiable (by simp) _
    have h₂ : DifferentiableAt ℝ V x := hV.smooth.differentiable (by simp) _
    rw [Pi.add_apply,fderiv_add h₁ h₂,add_apply,map_add,map_add]
    abel
  change (fderiv ℝ a x (V x) + fderiv ℝ V x (a x + V x)) i = _
  rw [hd,PiLp.sub_apply,h.advect T hx i]
  have ha' : S.Matches t θ (fun _ => 1) a := ha
  rw [ha'.advect T hx i,← Finset.sum_sub_distrib]
  rfl

theorem wall_slope (hx : x ∈ frontier D.carrier) {w : Sheet d ℝ}
    (hw : T.OuterSlope ε (modes (S.carrierModes A)) w) (t z θ : ℝ) :
    w t x z θ = -(∑ j, Layers.signal S.n (fun _ => 1) (S.modeDiff t x j j) θ) := by
  let a := fun y => modes (S.carrierModes A) t y z θ
  have ha : S.Matches t θ (fun _ => 1) a := S.carrier_matches A t θ z
  have hd : Piola.div a x = 0 := by
    have he : ∀ y ∈ D.carrier, Piola.div a y = 0 := by
      intro y hy
      rw [Piola.div]
      change Piola.tr (fderiv ℝ ((S.carrierModes A).eval t θ) y) = 0
      rw [FourierSum.eval_grad,map_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [map_smul,← Piola.div]
      change _ • Piola.div ((A l).U t) y = 0
      rw [(A l).sol t y hy,smul_zero]
    have hc : Continuous (Piola.div a) :=
      (Piola.tr (d := d)).continuous_of_finiteDimensional.comp
        (ha.smooth.continuous_fderiv (by simp))
    exact EqOn.closure (f := Piola.div a) (g := 0) he hc continuous_const
      (frontier_subset_closure hx)
  have hu := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => ha.deriv T hx j j)
  rw [hw.wall t x hx z θ,T.inward_wall hx,map_neg,inner_neg_left,inner_neg_right,neg_neg,← hu]
  change ⟪D.normal x,fderiv ℝ a x (D.normal x)⟫ =
    -(∑ i, fderiv ℝ a x (D.wallAxis i x) i)
  rw [Piola.div,Piola.tr_eq_sum] at hd
  simp only [wallAxis,D.normalExtension_eq hx,map_sub,map_smul,PiLp.sub_apply,PiLp.smul_apply,
    smul_eq_mul,Finset.sum_sub_distrib,hd,inner_coord,zero_sub,neg_neg]

end NavierStokes.Domain.SlipFamily
