module

public import NavierStokes.Layers.OuterMomentNormal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Exact first wall moment of the physical leading source (§4.3) -/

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

def bendSignal (t : ℝ) (x : Point d) (i : Fin d) (l : Fin S.count) :=
  -(wallProjection (D.normalExtension x) (T.bend (S.amplitudeLift T l) t x)) i

theorem thetaHeat_projection (t : ℝ) (x : Point d) (z θ : ℝ) (i : Fin d) :
    wallProjection (D.normalExtension x) (S.thetaHeat T t x z θ) i =
      Layers.signal S.n (fun l => wallSlope (S.n l) z) (S.bendSignal T t x i) θ := by
  simp only [thetaHeat,Finset.sum_apply,map_sum,sum_coord]
  apply Finset.sum_congr rfl
  intro l _
  rw [dz_peel (S.positive l),map_smul,PiLp.smul_apply,smul_eq_mul]
  simp [peel,Layers.mode,wallSlope,bendSignal,mul_comm]

theorem projected_adv (hx : x ∈ frontier D.carrier) (t z θ : ℝ) (i : Fin d) :
    let a := modes (S.carrierModes A)
    let V := S.thetaFront T
    wallProjection (D.normalExtension x)
      (TubeWidth.dx a t x z θ (V t x z θ) +
        TubeWidth.dx V t x z θ (a t x z θ + V t x z θ)) i =
      S.cellAdv t x i z θ - D.normalExtension x i *
        ∑ j, D.normalExtension x j * S.cellAdv t x j z θ := by
  dsimp only
  rw [wallProjection_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,inner_coord,
    S.front_adv T A hx t z θ i,mul_comm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (S.front_adv T A hx t z θ j)

theorem firstSource_eq (hx : x ∈ frontier D.carrier)
    (hu : ⟪D.normal x,U t x⟫ = 0)
    (hf : ∀ i, F.g i = wave (S.n i) (-1 / root (S.n i)))
    (hn : ∀ i, ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.amplitudeLift T i t) x)
    (hw : T.OuterSlope ε (modes (S.carrierModes A)) w) (z θ : ℝ) (i : Fin d) :
    TubeWidth.tangentPart D (S.firstSource T (modes (S.carrierModes A))
      (modes F + slowPart U) w) t x z θ i =
    S.cellSource t x i (S.bendSignal T t x i) z θ := by
  let a := modes (S.carrierModes A)
  let V := S.thetaFront T
  let R := S.thetaRadial T t x z θ
  let r := w t x z θ * z + (T.along (modes F + slowPart U) t x z θ +
       T.along (S.thetaBack T) t x z θ)
  let X := TubeWidth.dx a t x z θ (V t x z θ) +
    TubeWidth.dx V t x z θ (a t x z θ + V t x z θ)
  have hX : wallProjection (D.normalExtension x) X i =
      S.cellAdv t x i z θ - D.normalExtension x i *
        ∑ j, D.normalExtension x j * S.cellAdv t x j z θ :=
    S.projected_adv T A hx t z θ i
  have hR : wallProjection (D.normalExtension x) R = R := by
    rw [wallProjection_apply,D.normalExtension_eq hx,
      show ⟪D.normal x,R⟫ = 0 from (S.radial_matches T t z θ).tangent hx,zero_smul,sub_zero]
  have hr : (r • R) i = S.cellNormal t x i z θ := S.normal_adv T A hx hu hf hn hw z θ i
  have he : S.firstSource T a (modes F + slowPart U) w t x z θ =
      S.thetaHeat T t x z θ + X + r • R := by
    simp only [firstSource,Pi.add_apply,advective,X,V,r,R,smul_smul,add_smul]
    abel
  change wallProjection (D.normalExtension x)
    (S.firstSource T a (modes F + slowPart U) w t x z θ) i = _
  rw [he,map_add,map_add,map_smul,hR,PiLp.add_apply,PiLp.add_apply,hX,hr,
    S.thetaHeat_projection,cellSource]

end NavierStokes.Domain.SlipFamily

namespace NavierStokes.Domain.SlowFlow

open Layers TubeWidth

variable {d : ℕ} {D : Domain d} {B Q : Set (Point d)} {ε κ t : ℝ} {x : Point d}
  (S : D.SlowFlow B Q ε κ) (T : D.TubeWidth) (G : S.Ambient)
  (A : ∀ i, (S.A.mode i).Ambient) (F : FourierSum d (Fin S.A.count))

theorem firstSource_moment
    (hf : ∀ i, F.g i = wave (S.A.n i) (-1 / root (S.A.n i)))
    (hn : ∀ i t, t ∈ Icc 0 ε → ∀ x ∈ frontier D.carrier,
      ⟪D.normal x,F.F i t x⟫ = D.surfaceDiv (S.A.amplitudeLift T i t) x)
    {w : Sheet d ℝ} (hw : T.OuterSlope ε (modes (S.A.carrierModes A)) w)
    (ht : t ∈ Icc 0 ε) (hx : x ∈ frontier D.carrier) (i : Fin d) :
    Moment (fun z θ => TubeWidth.tangentPart D
      (S.A.firstSource T (modes (S.A.carrierModes A)) (modes F + slowPart G.U) w) t x z θ i)
      (-G.U t x i) := by
  have he : G.U t x = S.A.signal t x := by
    rw [← G.eq t ht (frontier_subset_closure hx)]
    exact PiLp.ext fun i => S.wall t ht x hx i
  have hu : ⟪D.normal x,G.U t x⟫ = 0 := by rw [he,S.A.signal_tangent t hx]
  simp_rw [S.A.firstSource_eq T A hx hu hf (fun j => hn j t ht x hx) hw]
  rw [he,S.A.signal_apply]
  exact S.A.cellSource_moment t x i _

end NavierStokes.Domain.SlowFlow
