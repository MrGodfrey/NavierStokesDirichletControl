module

public import NavierStokes.Layers.CollarTrace
public import NavierStokes.Spaces.HighWall

/-! # Wall divergence and derivatives of profiles in normal coordinates -/

@[expose] public section
noncomputable section

open Set Filter
open scoped RealInnerProductSpace ContDiff Topology

namespace NavierStokes.Domain

variable {d : ℕ} (D : Domain d) {y : Point d}

def surfaceDiv (b : Point d → Point d) (y : Point d) :=
  ∑ i, fderiv ℝ b y (D.wallAxis i y) i

theorem surfaceDiv_smooth {b : Point d → Point d} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (D.surfaceDiv b) := by
  apply ContDiff.sum
  intro i _
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    ((hb.fderiv_right (by simp)).clm_apply (D.wallAxis_smooth i))

theorem surfaceDiv_wallDiff {b : Point d → Point d} (hy : y ∈ closure D.carrier)
    (hb : DifferentiableAt ℝ b y) :
    D.surfaceDiv b y = ∑ i, D.wallDiff i (fun z => b z i) y := by
  apply Finset.sum_congr rfl
  intro i _
  have he : HasFDerivAt (fun z => b z i)
      (EuclideanSpace.proj (𝕜 := ℝ) i ∘L fderiv ℝ b y) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y hb.hasFDerivAt
  rw [wallDiff,he.hasFDerivWithinAt.fderivWithin (D.uniqueDiffOn_closure _ hy)]
  rfl

theorem surfaceDiv_eq (b : Point d → Point d) (hy : y ∈ frontier D.carrier) :
    D.surfaceDiv b y = Piola.tr (fderiv ℝ b y ∘L wallProjection (D.normal y)) := by
  rw [Piola.tr_eq_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [wallAxis,D.normalExtension_eq hy,wallProjection_apply,axis,
    EuclideanSpace.inner_single_right]

namespace TubeWidth

variable {D} (T : D.TubeWidth) {r : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → Point d → E}

theorem profile_deriv (hw : ContDiffAt ℝ ∞ W.uncurry (r,y)) (s : ℝ) (v : Point d) :
    fderiv ℝ W.uncurry (r,y) (s,v) =
      fderiv ℝ (W r) y v + s • deriv (fun t => W t y) r := by
  have hd := hw.differentiableAt (by simp)
  have h₁ : HasFDerivAt (W r) (fderiv ℝ W.uncurry (r,y) ∘L ContinuousLinearMap.inr ℝ ℝ _) y :=
    hd.hasFDerivAt.comp (f := fun z => (r,z)) y
      ((hasFDerivAt_const r y).prodMk (hasFDerivAt_id y))
  have h₂ : HasDerivAt (fun t => W t y) (fderiv ℝ W.uncurry (r,y) (1,0)) r :=
    (hd.hasFDerivAt.comp (f := fun t => (t,y)) r
      ((hasFDerivAt_id r).prodMk (hasFDerivAt_const y r))).hasDerivAt
  rw [h₁.fderiv,h₂.deriv,ContinuousLinearMap.comp_apply,← map_smul,← map_add]
  simp

theorem sample_deriv (hy : y ∈ frontier D.carrier) (hw : ContDiffAt ℝ ∞ W.uncurry (r,y)) :
    fderiv ℝ (T.sample W r) y =
      (fderiv ℝ (W r) y) ∘L wallProjection (D.normal y) +
        (fderiv ℝ T.depth y).smulRight (deriv (fun t => W t y) r) := by
  have hx := T.wall_subset hy
  have hd := (T.depth_smooth hx).differentiableAt (by simp)
  have hf := (T.foot_smooth hx).differentiableAt (by simp)
  have hg := (hd.hasFDerivAt.const_add r).prodMk hf.hasFDerivAt
  have hh : DifferentiableAt ℝ W.uncurry (r + T.depth y,T.foot y) := by
    rw [T.depth_wall hy,add_zero,T.foot_wall hy]
    exact hw.differentiableAt (by simp)
  have he : HasFDerivAt (T.sample W r) _ y :=
    hh.hasFDerivAt.comp (f := fun z => (r + T.depth z,T.foot z)) y hg
  rw [he.fderiv,T.depth_wall hy,add_zero,T.foot_wall hy]
  apply ContinuousLinearMap.ext
  intro v
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,T.foot_deriv_wall hy,
    profile_deriv hw]
  rfl

end TubeWidth
end NavierStokes.Domain
