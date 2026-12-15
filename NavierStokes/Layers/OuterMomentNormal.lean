module

public import NavierStokes.Layers.OuterMomentSignals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # The normal interaction including both the outer and inner repairs -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section

namespace NavierStokes.Domain.SlipFamily

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t θ z : ℝ} {x : Point d}
  (S : D.SlipFamily B (Ioo 0 ε) κ) (T : D.TubeWidth)
  (A : ∀ i, (S.mode i).Ambient)


variable {F : FourierSum d (Fin S.count)} {U : Flow d} {w : Sheet d ℝ}

theorem primitive_wave {n : ℕ} (hn : 0 < n) (z θ : ℝ) :
    wave n (wallPrimitive n z) θ = z * wave n 1 θ + wave n (-1 / root n) θ -
      radialTail (peel n (-1)) z θ := by
  rw [peel_tail hn,wave_scale]
  simp only [peel,Layers.mode,wave,wallPrimitive,wallFactor,← Complex.add_re,← Complex.sub_re]
  congr 1
  ring

theorem outer_normal (hx : x ∈ frontier D.carrier)
    (hu : ⟪D.normal x,U t x⟫ = 0)
    (hf : ∀ i, F.g i = wave (S.n i) (-1 / root (S.n i)))
    (hn : ∀ i, ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x)
    (z θ : ℝ) :
    T.along (modes F + slowPart U) t x z θ =
      -(∑ i, wave (S.n i) (-1 / root (S.n i)) θ * D.surfaceDiv (S.amplitudeLift T i t) x) := by
  simp only [TubeWidth.along,(T.director_eq (T.core_wall hx)).self_of_nhds,T.inward_wall hx,
    Pi.add_apply,modes,slowPart,FourierSum.eval,inner_neg_left,inner_add_right,hu,neg_zero,add_zero,Finset.sum_neg_distrib,
    inner_sum,real_inner_smul_right,hf,hn]

theorem back_normal (hx : x ∈ frontier D.carrier) (t z θ : ℝ) :
    T.along (S.thetaBack T) t x z θ =
      ∑ i, radialTail (peel (S.n i) (-1)) z θ * D.surfaceDiv (S.amplitudeLift T i t) x := by
  simp only [TubeWidth.along,(T.director_eq (T.core_wall hx)).self_of_nhds,
    thetaBack,Finset.sum_apply,TubeWidth.back,T.tailWeight_wall _ hx,
    inner_sum,real_inner_smul_right,real_inner_self_eq_norm_sq,T.inward_norm (T.wall_subset hx),
    one_pow,mul_one]

theorem normal_factor (hx : x ∈ frontier D.carrier)
    (hu : ⟪D.normal x,U t x⟫ = 0)
    (hf : ∀ i, F.g i = wave (S.n i) (-1 / root (S.n i)))
    (hn : ∀ i, ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x)
    (hw : T.OuterSlope ε (modes (S.carrierModes A)) w) (z θ : ℝ) :
    w t x z θ * z + (T.along (modes F + slowPart U) t x z θ +
       T.along (S.thetaBack T) t x z θ) =
      -(∑ j, Layers.signal S.n (fun l => wallPrimitive (S.n l) z) (S.modeDiff t x j j) θ) := by
  rw [S.wall_slope T A hx hw t z θ,S.outer_normal T hx hu hf hn z θ,S.back_normal T hx]
  simp only [Layers.signal,S.amplitudeDiv T hx,Finset.mul_sum,← Finset.sum_neg_distrib,
    Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin S.count)) (t := Finset.univ (α := Fin d)),
    Finset.sum_comm (s := Finset.univ (α := Fin S.count)) (t := Finset.univ (α := Fin d)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [primitive_wave (S.positive j)]
  ring

theorem normal_adv (hx : x ∈ frontier D.carrier)
    (hu : ⟪D.normal x,U t x⟫ = 0)
    (hf : ∀ i, F.g i = wave (S.n i) (-1 / root (S.n i)))
    (hn : ∀ i, ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x)
    (hw : T.OuterSlope ε (modes (S.carrierModes A)) w) (z θ : ℝ) (i : Fin d) :
    ((w t x z θ * z + (T.along (modes F + slowPart U) t x z θ +
       T.along (S.thetaBack T) t x z θ)) • S.thetaRadial T t x z θ) i =
      S.cellNormal t x i z θ := by
  rw [S.normal_factor T A hx hu hf hn hw,PiLp.smul_apply,smul_eq_mul,
    (S.radial_matches T t z θ).value hx i]
  simp only [cellNormal,normalPair,neg_mul,one_mul,Finset.sum_mul,Finset.sum_neg_distrib]

end NavierStokes.Domain.SlipFamily
