module

public import NavierStokes.Three.Input
public import NavierStokes.Three.Gap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniform L² bound for the full velocity ansatz including its variable wall layer. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Distributions ContDiff
noncomputable section

namespace NavierStokes.Three

open Domain Stress.External.Rigid

variable {D : Domain 3} {Q : Set (Point 3)} {ι J : Type}

open Linear Linear.Smoothing Real

variable {a b δ A B : ℝ} {k : ℕ}

open Stress Stress.Line Stress.Osc

namespace Data

variable [Fintype ι] [Fintype J] {M : Exterior D Q ι} {T : D.TubeWidth} {α : ι → Smooth ℝ}
    {I : Set ℝ} {W : J → Wave D I Q 2} {C : ℝ} {n : ℕ}
    {f g E : Fin 3 → Smooth (SpaceTime 3)} {p F : Smooth (SpaceTime 3)}

open Layers
attribute [local instance] Smoothing.compactCarrier

theorem size (h : Data M T n B δ α W f g p F E) (hc : Fixed M T n C)
    (hb : 0 ≤ B) (hd : δ ∈ Ioc 0 1) (l : J → ℕ) {L κ t : ℝ} (hκ : 0 < κ) (hL : 0 ≤ L)
    {Z : D.Velocity} {V : Point 3 → Point 3}
    (hv : LayerSize T κ δ (L*B) V)
    (hz : ⇑Z =ᵐ[D.bulk] M.outer T α δ t + signal l W (δ^4) t + V) :
    ‖Z‖ ≤ vol D 2 * (Fintype.card (Index ι J) * (C*B) + L*B) := by
  let U := fun i => spatialPath D 2 (M.profile_smooth T α δ W i)
  let c := fun i => pulseAt (rate M.n l δ) offset i t
  have he := M.mode_image T α δ l W t (U := U) fun i => spatialPath_ae D 2 _ _
  have hc' := hc.large
  apply Lp.norm_le_of_ae_bound (by positivity : 0 ≤ (Fintype.card (Index ι J) : ℝ)*(C*B)+L*B)
  filter_upwards [hz,ae_restrict_mem D.isOpen.measurableSet,he,
    Lp.coeFn_finsetSum Finset.univ (fun i => c i • U i t),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (U i t)),
    ae_all_iff.mpr (fun i => spatialPath_ae D 2 (M.profile_smooth T α δ W i) t)]
    with x hx hx' he' hs hs' hu
  rw [hx,Pi.add_apply,← he']
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · change ‖(∑ i, c i • U i t) x‖ ≤ _
    rw [hs,Finset.sum_apply,← Finset.card_univ,← nsmul_eq_mul,← Finset.sum_const]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [hs' i,Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (abs_cos_le_one _)).trans ?_
    change ‖spatialPath D 2 (M.profile_smooth T α δ W i) t x‖ ≤ _
    rw [hu i]
    exact (h.profile_jet hc hb hd (Nat.zero_le _) i t x (subset_closure hx')).base
  · refine (hv.size x hx').trans (mul_le_of_le_one_right (by positivity) ?_)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) Metric.infDist_nonneg) hd.1.le

end Data

end NavierStokes.Three
