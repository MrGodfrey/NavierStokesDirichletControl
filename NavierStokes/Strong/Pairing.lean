module

public import NavierStokes.Strong.Quadratic
public import NavierStokes.Linear.Mass
public import NavierStokes.Linear.Duality

/-! # Duality at an intermediate testing time -/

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

variable {q : Force D.Velocity a b} {m s : ℝ}
open Linear

set_option maxHeartbeats 600000

theorem Perturbation.pairing (h : Perturbation hd B a b x f w d q m)
    (hs : s ∈ Icc a b) (k : Linear.Solution D.VEmbed B a s x g u e)
    (hu : u s = 0) (hc : Dual (V := D.VGraph) (H := D.Velocity) D.VEmbed a s B C)
    {y : D.VGraph} {v : ℝ → D.VGraph} (hv : Linear.Solution D.VEmbed C a s y 0 v l) :
    ⟪D.VEmbed (w s),D.VEmbed y⟫ =
      ∫ t, ⟪f t - g t,D.VEmbed (v (reflect a s t))⟫ -
        D.trilinear hd (w t) (w t) (v (reflect a s t)) ∂timeMeasure a s := by
  have hr := h.equation.restrict le_rfl hs.1 hs.2
  rw [h.equation.strong.initial] at hr
  have hp := hc.pairing hs.1 (hr.sub k) hv
  rw [sub_self,map_zero,inner_zero_left,zero_add,Pi.sub_apply,hu,sub_zero] at hp
  refine hp.trans (integral_congr_ae ?_)
  have hm : timeMeasure a s ≤ timeMeasure a b :=
    Measure.restrict_mono (Ioo_subset_Ioo le_rfl hs.2) le_rfl
  filter_upwards [ae_mono hm h.quadratic] with t ht
  simp only [Pi.sub_apply,inner_sub_left]
  rw [real_inner_comm (D.VEmbed (v (reflect a s t))) (q t),ht,sub_right_comm]

end NavierStokes.Strong
