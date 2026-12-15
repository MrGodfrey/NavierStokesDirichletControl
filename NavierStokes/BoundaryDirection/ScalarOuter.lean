module

public import NavierStokes.BoundaryDirection.ScalarOuterLead
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# outer velocity and the inward speed estimate

Both the spatial Lipschitz bound and the error in the normal component are uniform over the family of time samples.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Pointwise Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave NormalOuter

namespace Blocks

variable {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K}

theorem outer_bound (T : D.TubeWidth) (a : ι → Tone) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J : Set ℝ} {K : Set (Point d)} {k : ℕ} {B : ℝ}
      {U : SpaceTime d → Point d} {v : ι → Driver D J K} (X : Blocks T k M B U v),
      3 ≤ k → B ≤ 1 → ∀ {I : Set ℝ} (s : T.Sample I),
        ‖X.outer a s.δ (s.t,s.x)‖ ≤ C*B*(Real.sqrt s.δ)⁻¹ ∧
        ‖fderiv ℝ (sectionAt (X.outer a s.δ) s.t) s.x‖ ≤ C*B*(Real.sqrt s.δ)⁻¹ ∧
        |⟪T.inward s.x,X.outer a s.δ (s.t,s.x)⟫ -
          (Real.sqrt s.δ)⁻¹ * normalSpeed v a s| ≤ C*B*Real.sqrt s.δ*(1+s.z) := by
  let L := outerBound a M
  refine ⟨5*max L 0,by positivity,?_⟩
  intro J K k B U v X hk hB I s
  have hM : 0 ≤ L := (zero_le_one.trans X.positive).trans (outerBound_ge a M)
  rw [max_eq_left hM]
  have hd : s.δ ∈ Ioc 0 1 := ⟨s.pos,s.small⟩
  have hb : B ∈ Icc 0 1 := ⟨X.nonneg,hB⟩
  have hx := subset_closure s.inside
  have H := (X.outer_data a (l:=1) hk hB hd).1
  have hh : 4*L*B*(Real.sqrt s.δ)⁻¹ ≤ 5*L*B*(Real.sqrt s.δ)⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hM) X.nonneg) (by positivity)
  have hv := H.velocity_space hM hb hd s.t hx
  refine ⟨hv.base.trans hh,(NormalOuter.jet_diff hv).base.trans hh,?_⟩
  let P := X.leading a 0 s.angle (s.t,T.foot s.x)
  let Q := X.leading a s.δ s.angle (s.t,s.x)
  let F := NormalOuter.regular s.δ (X.harmonic a) (X.higher a s.δ) (X.correction a s.δ)
  let α := Real.sqrt s.δ
  have ha : 0 < α := Real.sqrt_pos.mpr s.pos
  have hδ : s.δ ≤ α := (Real.le_sqrt s.pos.le s.pos.le).mpr (by nlinarith [s.pos,s.small])
  have hi : α⁻¹ * s.δ = α := by
    calc
      _ = α⁻¹ * (α*α) := congrArg (α⁻¹ * ·) (Real.mul_self_sqrt s.pos.le).symm
      _ = α := inv_mul_cancel_left₀ ha.ne' α
  have hF : ‖F (s.t,s.x)‖ ≤ 3*L*B*s.δ :=
    (H.regular_space hM hb (Ioc_subset_Icc_self hd) s.t hx).base
  have he : X.outer a s.δ (s.t,s.x) - α⁻¹ • P = α⁻¹ • (Q-P) + F (s.t,s.x) := by
    rw [outer,NormalOuter.velocity_eq,Pi.add_apply,Pi.smul_apply,smul_sub]
    change α⁻¹ • Q + F (s.t,s.x) - _ = _
    abel
  rw [← X.leading_normal a s,← real_inner_smul_right,← inner_sub_right,he]
  refine (abs_real_inner_le_norm ..).trans ?_
  rw [T.inward_norm s.tube,one_mul]
  have hz := s.zpos
  have hn := X.nonneg
  have hQ : ‖α⁻¹ • (Q-P)‖ ≤ α⁻¹ * (L*B*s.δ*(2+s.z)) := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (X.leading_distance a s hk hB) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add hQ hF).trans ?_)
  calc
    _ = L*B*(α⁻¹*s.δ)*(2+s.z) + 3*L*B*s.δ := by ring
    _ ≤ L*B*α*(2+s.z) + 3*L*B*α := by
      rw [hi]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ (by positivity))
    _ ≤ _ := by
      change _ ≤ 5*L*B*α*(1+s.z)
      linarith only [show 0 ≤ L*B*α*s.z by positivity]

end Blocks

end NavierStokes.BoundaryDirection
