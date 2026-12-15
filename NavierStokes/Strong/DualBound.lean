module

public import NavierStokes.Strong.Pairing

/-! # From the reversed test identity to the kinetic norm -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Strong

variable {n : ℕ} {D : Domain n} {hd : n = 2 ∨ n = 3}
    {N : D.VGraph →L[ℝ] D.Velocity →L[ℝ] D.Velocity}
    {a b : ℝ} {x : D.VGraph} {f d g : ℝ → D.Velocity} {w : ℝ → D.VGraph}
    {F : NavierStokes.Force n}

variable {B C : ℝ → D.VGraph →L[ℝ] D.Velocity} {u : ℝ → D.VGraph} {e l : ℝ → D.Velocity}
    {r : ℝ} {A : LinearFlow (V := D.VGraph) (H := D.Velocity) D.VEmbed a b} {R : Response A N}

variable {q : Force D.Velocity a b} {m s M L : ℝ}
open Linear

set_option maxHeartbeats 600000

theorem Perturbation.dual_bound (h : Perturbation hd B a b x f w d q m)
    (hs : s ∈ Icc a b) (k : Linear.Solution D.VEmbed B a s x g u e)
    (hu : u s = 0) (hc : Dual (V := D.VGraph) (H := D.Velocity) D.VEmbed a s B C)
    (hr : BoundedDrift (V := D.VGraph) (H := D.Velocity) C a s M)
    (hL : 0 ≤ L)
    (ht : ∀ (y : D.VGraph) (v : ℝ → D.VGraph) (p : ℝ → D.Velocity), ‖D.VEmbed y‖ = 1 →
      Linear.Solution D.VEmbed C a s y 0 v p →
      (∫ t, ⟪f t - g t,D.VEmbed (v (reflect a s t))⟫ -
        D.trilinear hd (w t) (w t) (v (reflect a s t)) ∂timeMeasure a s) ≤ L) :
    ‖D.VEmbed (w s)‖ ≤ L := by
  by_cases hz : D.VEmbed (w s) = 0
  · rwa [hz,norm_zero]
  let y := ‖D.VEmbed (w s)‖⁻¹ • w s
  have hp := norm_pos_iff.mpr hz
  have hy : ‖D.VEmbed y‖ = 1 := by
    unfold y
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  obtain ⟨v,p,hv⟩ := Linear.solve (V := D.VGraph) (H := D.Velocity) (i := D.VEmbed)
    D.VEmbed_isCompactOperator D.VEmbed_injective hr.continuous
    (show MemLp (0 : ℝ → D.Velocity) 2 (timeMeasure a s) from MemLp.zero) hs.1 y
  have hh := (h.pairing hs k hu hc hv).trans_le (ht y v p hy hv)
  unfold y at hh
  rwa [map_smul,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,
    ← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul] at hh

end NavierStokes.Strong
