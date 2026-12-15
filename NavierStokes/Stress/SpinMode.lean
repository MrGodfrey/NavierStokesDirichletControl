module

public import NavierStokes.Stress.SpinForce

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff RealInnerProductSpace Distributions

noncomputable section

namespace NavierStokes.Stress.External.Rigid

open Domain NavierStokes.Potential

variable {D : Domain 3} {p : Point 3} {f g : Point 3 → ℝ} {H J : 𝓓(D.region, ℝ)}

open Torque

/-- A complex vertical wave represented by two compact real inputs, together
with ambient smooth representatives for the potentials. -/
structure Mode (D : Domain 3) (Q : Set (Point 3)) where
  realInput : 𝓓(D.region, ℝ)
  imagInput : 𝓓(D.region, ℝ)
  realPotential : Point 3 → ℝ
  imagPotential : Point 3 → ℝ
  realSupport : tsupport realInput ⊆ Q
  imagSupport : tsupport imagInput ⊆ Q
  realRep : WaveRep D realInput realPotential
  imagRep : WaveRep D imagInput imagPotential

variable {Q : Set (Point 3)} (M : Mode D Q)

def Mode.leading : momentSpace D field :=
  leadingMoment D M.realInput + leadingMoment D M.imagInput

def Mode.force (T : D.TubeWidth) (n : ℕ) :=
  firstForce T n M.realInput M.imagInput M.realPotential M.imagPotential

theorem Mode.force_spec (T : D.TubeWidth) (n : ℕ) :
    ContDiff ℝ ∞ (M.force T n) ∧ HasCompactSupport (M.force T n) ∧
    tsupport (M.force T n) ⊆ Q := by
  obtain ⟨hs,hc,hu⟩ := firstForce_compact T n M.realRep M.imagRep
  exact ⟨hs,hc,hu.trans (union_subset M.realSupport M.imagSupport)⟩

def Mode.moment (T : D.TubeWidth) (n : ℕ) : StrongDual ℝ (Point 3) :=
  physicalMoment D _ (M.force_spec T n).1.continuous.continuousOn

theorem Mode.moment_apply (T : D.TubeWidth) (n : ℕ) (p : Point 3) :
    M.moment T n p = ∫ x, ⟪M.force T n x,field p x⟫ ∂D.bulk := rfl

/-- Every target is attained by changing only the imaginary input. -/
theorem prescribed_spin (hQ : D.IsInteriorControl Q)
    (hp : p ∈ tangentMotions D field) (hu : p 2 = 1)
    {n : ℕ} (hn : 0 < n) (target : ℝ) :
    ∃ M : Mode D Q, ∀ T : D.TubeWidth, M.moment T n p = target := by
  obtain ⟨H,f,hH,hf,he⟩ := positive_spin hQ hp hu
  let a := (Area.surfaceScale 3 : ℝ) * target * denom n / spinEnergy D p f
  have hs : tsupport (a • spinInput p H) ⊆ Q :=
    (tsupport_smul_subset_right (fun _ => a) (spinInput p H)).trans
      ((spinInput_support p H).trans hH)
  refine ⟨⟨H,a • spinInput p H,f,a • act p f,hH,hs,hf,(hf.spin hp).scale a⟩,fun T => ?_⟩
  apply mul_left_cancel₀ (NNReal.coe_pos.mpr (Area.surfaceScale_pos 3)).ne'
  rw [Mode.moment_apply,Mode.force]
  dsimp only
  rw [firstForce_spin T n hf hp a,show a * spinEnergy D p f = _ from div_mul_cancel₀ _ he.ne',
    mul_comm _ (denom n),inv_mul_cancel_left₀ (denom_pos hn).ne']

/-- Physical two-sign conclusion of the torque-wave lemma. -/
theorem torquewave (hQ : D.IsInteriorControl Q) (hp : p ∈ tangentMotions D field)
    (hu : p 2 = 1) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∃ A B : Mode D Q, ∀ T : D.TubeWidth,
      A.moment T n p = 1 ∧ B.moment T m p = -1 := by
  obtain ⟨A,hA⟩ := prescribed_spin hQ hp hu hn 1
  obtain ⟨B,hB⟩ := prescribed_spin hQ hp hu hm (-1)
  exact ⟨A,B,fun T => ⟨hA T,hB T⟩⟩

end NavierStokes.Stress.External.Rigid
