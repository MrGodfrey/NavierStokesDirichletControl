module

public import NavierStokes.NormalWave.Laplacian
public import NavierStokes.NormalWave.Direction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The leading boundary gradient and its demodulated error

The first-order error is expressed before multiplication by the carrier
wave. No power of the frequency is lost by differentiating this error.
-/

@[expose] public section

open Set Filter
open scoped ContDiff RealInnerProductSpace Topology

noncomputable section

namespace NavierStokes.NormalWave

variable {d : ℕ}

open Complex

variable {D : Domain d} {T : D.TubeWidth} {S : Set (Point d)} {e x : Point d} {m : ℕ}
  {u : Scalar d} {K : ℝ}

def incident (D : Domain d) (e : Point d) (i : Fin d) (x : Point d) : ℂ :=
  -(D.normal x i : ℂ) - I * (direction D e x i : ℂ)

theorem Phase.incident_eq (P : Phase T e S m) (he : ‖e‖ = 1) (hx : x ∈ S) (i : Fin d) :
    part i P.val x * (-(speed T e x : ℂ)⁻¹) = incident D e i x := by
  have hs : 0 < speed T e x := lt_trans (by norm_num : (0:ℝ) < 1/2) (P.patch_mem hx).2
  have h₁ : (speed T e x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hs.ne'
  rw [part,P.derivative hx,axes,axes,incident,direction_eq T he (P.wall hx),
    PiLp.smul_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,root,
    ofRealCLM_apply,ofRealCLM_apply,ofReal_mul,ofReal_inv,ofReal_sub,ofReal_mul,
    T.inward_wall (P.wall hx),PiLp.neg_apply,ofReal_neg]
  field_simp
  ring

namespace Packet

variable (W : Packet T e S m)

theorem principal_trace (hx : x ∈ S) (K : ℝ) (u : Scalar d) :
    W.principal K u x = u x := by
  unfold principal expansion series
  have h (j : ℕ) (hj : j ∈ Finset.range (m+1)) (h : j ≠ 0) :
      ((K:ℂ)⁻¹)^j * W.E.coeff j u x = 0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [W.E.higher k u hx,Pi.zero_apply,mul_zero]
  rw [Finset.sum_eq_single_of_mem 0 (by simp) h,pow_zero,one_mul,W.E.leading u hx]

theorem as_wave {x : Point d} (u : Scalar d)
    (hk : ((K:ℂ)*W.P.val x).re ≤ 1) :
    W.potential K u x = (K:ℂ)⁻¹ * wave K W.P.val (W.principal K u) x := by
  simp only [potential,lower,pow_one,modulate,carrier,damping_eq 0 hk,pow_zero,one_mul,wave]

theorem principal_smooth (hx : x ∈ S) (K : ℝ) (hu : ContDiff ℝ ∞ u) :
    ContDiffAt ℝ ∞ (W.principal K u) x := by
  refine (series_smooth (a := fun j => W.E.coeff j u) (n := m) ?_ K).self_of_nhds
  intro j _
  exact (((W.E.coeff_local j).near.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds u hu)

theorem gradient_trace (he : ‖e‖ = 1) (hx : x ∈ S)
    (hK : 1 ≤ K) (hu : ContDiff ℝ ∞ u) {A : ℝ}
    (hA : u x = -(speed T e x : ℂ)⁻¹ * A) (i : Fin d) :
    part i (W.potential K u) x =
      exp ((K:ℂ)*plane e x) * ((A:ℂ) * incident D e i x +
        (K:ℂ)⁻¹ * part i (W.principal K u) x) := by
  have hp := (W.P.smooth.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds
  have hk : ((K:ℂ)*W.P.val x).re < 1 := by simp [W.P.at_wall hx]
  have hs : ContinuousAt (fun y => ((K:ℂ)*W.P.val y).re) x :=
    reCLM.continuous.continuousAt.comp (continuousAt_const.mul hp.continuousAt)
  have ha : W.potential K u =ᶠ[𝓝 x] fun y => (K:ℂ)⁻¹ * wave K W.P.val (W.principal K u) y :=
    (hs.eventually (gt_mem_nhds hk)).mono fun _ hy => W.as_wave u hy.le
  have h₁ := W.principal_smooth hx K hu
  have hz : (K:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans_le hK).ne'
  rw [part_congr ha,part_scale (wave_smooth hp h₁ _),part_wave hp h₁,
    W.principal_trace hx,hA,← W.P.incident_eq he hx,W.P.at_wall hx]
  change _ = exp ((K:ℂ)*(I * ⟪e,x⟫)) * _
  field_simp
  ring

end Packet

end NavierStokes.NormalWave
