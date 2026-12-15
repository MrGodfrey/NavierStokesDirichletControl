module

public import NavierStokes.NormalWave.Packet
public import NavierStokes.Layers.CollarSide
import Mathlib.Tactic.Linarith

/-!
# Local Laplacian identity and support of the extended defect

Truncating the exponential outside the fluid does not change the
Laplacian in the domain. Both amplitudes vanish off the input support.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} {T : D.TubeWidth} {S : Set (Point d)} {e : Point d} {m : ℕ}
  {x : Point d} {p u : Scalar d} {A : Operator d}

theorem lap_congr (h : p =ᶠ[𝓝 x] u) : lap p x = lap u x := by
  refine Finset.sum_congr rfl fun i _ => part_congr ?_ i
  exact h.eventually_nhds.mono fun _ hy => part_congr hy i

theorem LocalOp.near (h : LocalOp S A) :
    ∀ᶠ x in 𝓝ˢ S, ∀ u : Scalar d, ContDiff ℝ ∞ u → Near x (A u) := by
  refine eventually_nhdsSet_iff_forall.mpr fun x hx => ?_
  filter_upwards [(h.smooth.filter_mono (nhds_le_nhdsSet hx)).eventually_nhds] with z hz u hu
  exact hz.mono fun _ hy => hy u hu.contDiffAt

namespace Packet

variable (W : Packet T e S m)

theorem expansion_near :
    ∀ᶠ x in 𝓝ˢ S, ∀ u : Scalar d, ContDiff ℝ ∞ u →
      ∀ K : ℂ, Near x (W.E.potential K m u) := by
  have h := (eventually_all_finite (finite_Iic m)).mpr
    (fun j _ => (W.E.coeff_local j).near)
  filter_upwards [h,near_of_smooth W.P.smooth] with x hx hp u hu K
  apply series_smooth
  intro j hj
  filter_upwards [hx j hj u hu,hp] with z hv hp'
  exact wave_smooth hp' hv K

theorem laplace :
    ∀ᶠ x in 𝓝ˢ S, x ∈ D.carrier → ∀ u : Scalar d, ContDiff ℝ ∞ u →
      ∀ K : ℝ, 1 ≤ K → lap (W.potential K u) x = W.remainder K u x := by
  filter_upwards [W.expansion_near,W.P.smooth,W.P.decay,W.P.identity,
    W.E.principal_laplace W.P.smooth m,patch_near W.P.patch_mem] with
    x hx hp hd hi he ht hD u hu K hK
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hn : (W.P.slopeFn x).re < 0 := hd.trans (by norm_num)
  have h₀ : (K : ℂ) ≠ 0 := ofReal_ne_zero.mpr hK'.ne'
  have hz : 0 < T.depth x := (T.tubePoint_inside (T.depth_lt ht.1) (T.foot_mem ht.1)).mp
    ((T.tubePoint_coords ht.1).symm ▸ hD)
  have hk : ((K:ℂ)*W.P.val x).re < 1 := by
    rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,W.P.real_part]
    exact (mul_neg_of_pos_of_neg hK' (mul_neg_of_pos_of_neg hz hn)).trans zero_lt_one
  have hs : ContinuousAt (fun y => ((K:ℂ)*W.P.val y).re) x :=
    reCLM.continuous.continuousAt.comp (continuousAt_const.mul hp.continuousAt)
  have ha : W.potential K u =ᶠ[𝓝 x] fun y => (K:ℂ)⁻¹ * W.E.potential K m u y :=
    (hs.eventually (gt_mem_nhds hk)).mono fun _ hy => W.potential_eq hy.le u
  rw [lap_congr ha,lap_scale (hx u hu K),he u hu K h₀,W.remainder_eq hk.le hn.ne h₀]
  change pair W.P.val W.P.val x = _ at hi
  rw [hi]
  rfl

theorem vanish {u : Scalar d} (hu : u =ᶠ[𝓝 x] 0) (K : ℝ) :
    W.potential K u x = 0 ∧ W.remainder K u x = 0 := by
  have hp : W.principal K u x = 0 := by
    simp [principal,expansion,series,fun j => (W.E.coeff_local j).zero_at hu]
  have he : expansion W.E.error m K u x = 0 := by
    simp [expansion,series,fun j => (W.E.error_local j).zero_at hu]
  have ht : lap (W.E.coeff m u) x = 0 := (W.E.coeff_local m).laplace.zero_at hu
  simp [potential,remainder,lower,modulate,source,defect,terminal,hp,he,ht]

end Packet

end NavierStokes.NormalWave
