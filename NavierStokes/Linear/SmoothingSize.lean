module

public import NavierStokes.Linear.SmoothingScaled
public import NavierStokes.Linear.SmoothingExponents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cost of a time rescaling for smoothed vector forces -/


@[expose] public section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace Topology NNReal
noncomputable section
namespace NavierStokes.Linear

open Domain

open scoped ContDiff
namespace Smoothing

open Stress Stress.Line Stress.Smooth
variable {n : ℕ} {D : Domain n} {Q : Set (Point n)} {j : Fin n}
    {I J : Set ℝ} {a h : ℝ} {χ : Smooth ℝ}

open Real

def size (T : ℝ) (N : ℕ) (h r σ : ℝ) :=
  exp (T * (h⁻¹)^4) * √r * σ⁻¹^N

theorem size_pos {r σ : ℝ} (hr : 0 < r) (hs : 0 < σ) (T : ℝ) (N : ℕ) (h : ℝ) :
    0 < size T N h r σ := by unfold size; positivity

theorem cost_shift {M : ℝ} (hM : 0 ≤ M) (J : ℝ) (hh : h ∈ Ioc 0 1) :
    M * exp (J * (h⁻¹)^4) ≤ exp ((M+J) * (h⁻¹)^4) := by
  rw [add_mul,exp_add]
  have hu := mul_le_mul_of_nonneg_left (Iteration.Estimate.hcost hh.1 hh.2) hM
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  linarith only [hu,add_one_le_exp (M*(h⁻¹)^4)]

theorem size_scaled {M T r σ : ℝ} {k N : ℕ} (hM : 0 ≤ M) (hh : h ∈ Ioc 0 1)
    (hr : 0 < r) (hσ : 0 < σ) (hsh : σ ≤ h) :
    M * size T N h r σ * h⁻¹^k ≤ size (M+T) (N+k) h r σ := by
  unfold size
  rw [pow_add,← mul_assoc,← mul_assoc,← mul_assoc]
  have h₀ := hh.1
  exact mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (cost_shift hM T hh) (by positivity)) (by positivity))
    (pow_le_pow_left₀ (inv_pos.mpr h₀).le ((inv_le_inv₀ h₀ hσ).mpr hsh) _)
    (by positivity) (by positivity)

theorem scale_enough {M J ε r σ : ℝ} {l N : ℕ} (hM : 0 ≤ M) (hε : 0 < ε)
    (hJ : 0 ≤ J) (hh : h ∈ Ioc 0 1) (hr : 0 < r) (hσ : 0 < σ) (hs : σ ≤ h)
    (hl : l ≤ N) :
    M * σ⁻¹^l * (exp (J*(h⁻¹)^4) * r) ≤ size (M/ε+J) N h r σ ^ 2 * ε := by
  have h₀ := hh.1
  have h₁ := (one_le_inv₀ hσ).mpr (hs.trans hh.2)
  have hd := cost_shift (div_nonneg hM hε.le) J hh
  have ht : 1 ≤ exp ((M/ε+J)*(h⁻¹)^4) := one_le_exp (by positivity)
  have he := hd.trans (show exp ((M/ε+J)*(h⁻¹)^4) ≤ _ from
    le_self_pow₀ ht (by decide : 2 ≠ (0:ℕ)))
  have hz := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hr.le) (show 0 ≤ σ⁻¹^l by positivity)
  have ht' := pow_le_pow_right₀ h₁ (hl.trans (show N ≤ N*2 by omega))
  unfold size
  rw [mul_pow,mul_pow,sq_sqrt hr.le,← pow_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hz.trans
    (mul_le_mul_of_nonneg_left ht' (by positivity))) hε.le)
  field_simp

def columns {F : NavierStokes.Force n} (hf : ContDiff ℝ ∞ F) (i : Fin n) :
    Smooth (SpaceTime n) :=
  ⟨fun z => F z i,contDiff_euclidean.mp hf i⟩

theorem columns_support {F : NavierStokes.Force n} (hf : ContDiff ℝ ∞ F) (i : Fin n) :
    tsupport (columns hf i).val ⊆ tsupport F := by
  apply closure_mono
  intro z hz h
  change F z = 0 at h
  exact hz (by change F z i = 0;rw [h];rfl)

theorem columns_full {F : NavierStokes.Force n} (hf : ContDiff ℝ ∞ F) (i : Fin n)
    {k : ℕ} {M : ℝ} (hb : Full k F M) : Full k (columns hf i).val M := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) i
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    rw [one_mul]
    exact PiLp.norm_apply_le z i
  intro z
  exact ((hb z).map hf.contDiffAt L).mono (mul_le_of_le_one_left (hb z).nonneg hL)


theorem smooth_cost [NeZero n] (D : Domain n) (d : ℕ) {J ε : ℝ} (hJ : 1 ≤ J) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ {a h r σ : ℝ}, h ∈ Ioc 0 1 → 0 < r → 0 < σ → σ ≤ h →
      ∀ {G : Background n} {K : Set (Point n)} {x : D.VGraph} {F : NavierStokes.Force n}
        {u : ℝ → D.VGraph} {e : D.Path},
      SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*r) F u e →
      Full d F (size T N h r σ ^ 2 * ε) := by
  let M := ∑ i ∈ Finset.range (d+1), coeff D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => coeff_nonneg D i
  refine ⟨2*(n+1+d),M/ε+J,hJ.trans (le_add_of_nonneg_left (by positivity)),?_⟩
  intro a h r σ hh hr hσ hs G K x F u e hc z i hi
  refine (hc.derivatives i z).trans ?_
  have h₁ := Finset.single_le_sum (f := coeff D) (fun j _ => coeff_nonneg D j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (by positivity))
    (by positivity)).trans (scale_enough hM hε (zero_le_one.trans hJ) hh hr hσ hs (by omega))

open Stress.BoxVolume

theorem smooth_box {D : Domain 2} {l r : Fin 2 → ℝ} {K : Set (Point 2)}
    (hlr : ∀ i, l i < r i) (hQ : D.IsInteriorControl (region l r))
    (hk : IsCompact K) (hi : K ⊆ region l r) (k : ℕ) {J : ℝ} (hJ : 1 ≤ J) :
    ∃ N : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∀ {a h ρ σ : ℝ}, h ∈ Ioc 0 1 → 0 < ρ → 0 < σ → σ ≤ h →
      ∀ {G : Background 2} {x : D.VGraph} {F : NavierStokes.Force 2}
        {u : ℝ → D.VGraph} {e : D.Path}
        (hc : SmoothControl D G K a h x σ (exp (J*(h⁻¹)^4)*ρ) F u e),
      let B := size T N h ρ σ
      BoxAnswer D (Ioo a (a+2*h/3)) (region l r) k (columns hc.smooth) B (B^2) ∧
        (∀ i, Full k (columns hc.smooth i).val (B^2)) := by
  obtain ⟨d,_,ε,M,hε,hM,hf⟩ := scaled_moments hlr hQ hk hi k
  obtain ⟨N,T,hT,ht⟩ := smooth_cost D d hJ hε.1
  have hm := zero_le_one.trans hM
  refine ⟨N+k,M+T,hT.trans (le_add_of_nonneg_left hm),?_⟩
  intro a h ρ σ hh hρ hσ hs G x F u e hc
  exact hf hh (size_pos hρ hσ T N h) (size_scaled hm hh hρ hσ hs)
    (columns hc.smooth) (fun i => (columns_support hc.smooth i).trans hc.support)
    (fun i => columns_full hc.smooth i (ht hh hρ hσ hs hc))

end Smoothing
end NavierStokes.Linear
