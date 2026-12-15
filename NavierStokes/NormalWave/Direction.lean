module

public import NavierStokes.NormalWave.Root
import Mathlib.Tactic.Ring

/-!
# Oriented unit tangential direction of a linear phase

The same definition works for a direction and its opposite.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

variable {D : Domain d} {T : D.TubeWidth} {x : Point d}

def direction (D : Domain d) (e x : Point d) : Point d :=
  ‖e - ⟪D.normal x,e⟫ • D.normal x‖⁻¹ • (e - ⟪D.normal x,e⟫ • D.normal x)

theorem direction_neg (D : Domain d) (e x : Point d) :
    direction D (-e) x = -direction D e x := by
  have h : -e - ⟪D.normal x,-e⟫ • D.normal x = -(e - ⟪D.normal x,e⟫ • D.normal x) := by
    simp [inner_neg_right,sub_eq_add_neg,add_comm]
  rw [direction,direction,h,norm_neg,smul_neg]

theorem patch_neg (T : D.TubeWidth) (e : Point d) : patch T (-e) = patch T e := by
  simp [patch,speed,slope,inner_neg_left]

theorem speed_eq (T : D.TubeWidth) {e : Point d} (he : ‖e‖ = 1) (hx : x ∈ frontier D.carrier) :
    speed T e x = ‖e - ⟪D.normal x,e⟫ • D.normal x‖ := by
  rw [speed,slope,T.inward_wall hx,inner_neg_right,neg_sq,← Real.sqrt_sq
    (norm_nonneg (e - ⟪D.normal x,e⟫ • D.normal x)),norm_sub_sq_real,he,norm_smul,
    D.normal_unit hx,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
    real_inner_comm e (D.normal x)]
  congr 1
  ring

theorem direction_eq (T : D.TubeWidth) {e : Point d} (he : ‖e‖ = 1)
    (hx : x ∈ frontier D.carrier) :
    direction D e x = (speed T e x)⁻¹ • (e - slope T e x • T.inward x) := by
  rw [speed_eq T he hx,slope,T.inward_wall hx,inner_neg_right,neg_smul,smul_neg,neg_neg,
    ← real_inner_comm e (D.normal x)]
  rfl

end NavierStokes.NormalWave
