module

public import NavierStokes.BoundaryDirection.WaveData
public import NavierStokes.BoundaryDirection.WaveCoupled
public import NavierStokes.NormalOuter.Foot
public import NavierStokes.NormalOuter.Velocity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normal projection of the first outer coefficient

At the foot point the zeroth coefficient has exactly the prescribed inward component. The affine dependence on the layer thickness controls the remaining term.
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.BoundaryDirection

variable {d : ℕ}

open Domain Linear NormalWave NormalOuter

namespace Blocks

variable {D : Domain d} {T : D.TubeWidth} {J I : Set ℝ} {K : Set (Point d)}
    {k : ℕ} {B M δ : ℝ} {U : SpaceTime d → Point d} {ι : Type} [Fintype ι]
    {v : ι → Driver D J K}

variable (X : Blocks T k M B U v) (a : ι → Tone) (s : T.Sample I)

theorem leading_affine (δ θ : ℝ) (p : SpaceTime d) :
    X.leading a δ θ p - X.leading a 0 θ p =
      δ • (X.leading a 1 θ p - X.leading a 0 θ p) := by
  simp only [leading,LinearBlock.leading,Finset.sum_apply,Pi.add_apply,
    Pi.smul_apply,zero_smul,one_smul,add_zero,Finset.sum_add_distrib,← Finset.smul_sum]
  module

theorem leading_normal :
    ⟪T.inward s.x,X.leading a 0 s.angle (s.t,T.foot s.x)⟫ = normalSpeed v a s := by
  rw [T.inward_eq s.tube]
  simp only [leading,LinearBlock.leading,Finset.sum_apply,Pi.smul_apply,
    zero_smul,add_zero,inner_sum,angular,real_inner_smul_right]
  exact Finset.sum_congr rfl fun i _ => congrArg ((a i).signal s.angle * ·)
    ((v i).normal s.t _ (T.foot_mem s.tube))

theorem leading_distance (hk : 3 ≤ k) (hB : B ≤ 1) :
    ‖X.leading a s.δ s.angle (s.t,s.x) - X.leading a 0 s.angle (s.t,T.foot s.x)‖ ≤
      outerBound a M * B * s.δ * (2+s.z) := by
  let L := outerBound a M
  have hδ : s.δ ∈ Ioc 0 1 := ⟨s.pos,s.small⟩
  have h₁ := (X.outer_data a (l:=1) hk hB hδ).1.leading
  have h₂ := (X.outer_data a (l:=1) hk hB (right_mem_Ioc.mpr zero_lt_one)).1.leading
  have h₀ : leadCost a*M ≤ L := (le_max_right ..).trans (le_max_left ..)
  have h₃ := X.lead_bound a (δ:=0) (by simp)
  let p := (s.t,T.foot s.x)
  have hp : p.2 ∈ closure D.carrier := T.foot_closure s.tube
  have ha := (h₂.bound s.angle p hp).base
  have hb := (h₃.bound s.angle p hp).base.trans (mul_le_mul_of_nonneg_right h₀ X.nonneg)
  have hc := foot_value T (k:=2) (slice_smooth h₁.smooth s.angle)
    (fun y hy => h₁.bound s.angle (s.t,y) hy) s.inside s.core
  rw [s.depth_eq] at hc
  have hd : ‖X.leading a s.δ s.angle p - X.leading a 0 s.angle p‖ ≤ s.δ*(L*B+L*B) := by
    rw [leading_affine,norm_smul,Real.norm_of_nonneg s.pos.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add ha hb)) s.pos.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (X.leading a s.δ s.angle p) _).trans
    ((add_le_add hc hd).trans (le_of_eq (by unfold L;ring)))

end Blocks

end NavierStokes.BoundaryDirection
