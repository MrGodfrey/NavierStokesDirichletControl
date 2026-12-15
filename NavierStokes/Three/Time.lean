module

public import NavierStokes.Three.ExteriorData
public import NavierStokes.Three.Fixed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A constant time dilation preserves the compact-mode bounds, with one
additional inverse time factor on the heat load. -/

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

open Stress.Smooth
variable {I I' : Set ℝ} {r R h C : ℝ}

theorem dilate_time {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : ℝ → G}
    (hs : ContDiff ℝ ∞ f) (hf : ∀ t, JetBound k f t B)
    (hR : 1 ≤ R) (hr : 0 ≤ r) (a t : ℝ) :
    JetBound k (fun s => r • f (a+R*s)) t (r*(B*R^k)) := by
  let L := R • ContinuousLinearMap.id ℝ ℝ
  let F := fun t => f (a+t)
  have hF : ContDiff ℝ ∞ F := hs.comp (contDiff_const.add contDiff_id)
  have hL : ‖L‖ ≤ R := L.opNorm_le_bound (by positivity) fun x => by
    change ‖R*x‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans hR)]
  apply jet_scale (u := F ∘ L) _ (hF.comp L.contDiff) hr
  intro j hj
  rw [L.iteratedFDeriv_comp_right hF t (by simp : (j : ℕ∞ω) ≤ ∞)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  unfold F
  rw [iteratedFDeriv_comp_add_left]
  apply mul_le_mul (hf _ j hj) _ (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf t).nonneg
  simpa using (pow_le_pow_left₀ (norm_nonneg L) hL j).trans (pow_le_pow_right₀ hR hj)

theorem dilate_full {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : SpaceTime 3 → G}
    (hs : ContDiff ℝ ∞ f) (hf : Full k f B) (hR : 1 ≤ R) (hr : 0 ≤ r) (a : ℝ) :
    Full k (r • (f ∘ slot a R)) (r*(B*R^k)) := by
  intro z
  exact jet_scale (slot_jet hs hR (le_of_eq (abs_of_pos (zero_lt_one.trans_le hR)))
    z (hf (slot a R z))) (hs.comp (slot_smooth a R)) hr

theorem dilate_heat (f : Proto) (x : Point 3) :
    (fun s => (scalarHeat (pull a R (Smooth.const r) f)).val (s,x)) =
      fun s => r • (((R-1) • (fun t => (Osc.dt 3 f).val (t,x)) +
        (fun t => (scalarHeat f).val (t,x))) (a+R*s)) := by
  funext t
  have he : ev (t,x) (Osc.dt 3 (pull a R (Smooth.const r) f)) =
      r * (ev (a+R*t,x) (Osc.dt 3 f)*R) := by
    have hh := atTime_dt (pull a R (Smooth.const r) f) t x
    have hy : HasDerivAt (fun y => a+R*y) R t := by simpa using (((hasDerivAt_id' t).const_mul R).const_add a)
    have hz : HasDerivAt (fun s => atTime f s x) (ev (a+R*t,x) (Osc.dt 3 f)) ((fun y => a+R*y) t) := atTime_dt f (a+R*t) x
    have hq := (hz.comp t hy).const_mul r
    exact hh.unique hq
  have hg (i) : (spatialAxes 3).d i (pull a R (Smooth.const r) f) =
      pull a R (Smooth.const r) ((spatialAxes 3).d i f) := by
    apply Smooth.ext
    rintro ⟨t,y⟩
    exact pull_spatial _ _ _ _ _ _ _
  change ev (t,x) (scalarHeat (pull a R (Smooth.const r) f)) = r * ((R-1) * ev (a+R*t,x) (Osc.dt 3 f) + ev (a+R*t,x) (scalarHeat f))
  simp only [scalarHeat,map_sub,map_sum,he,hg,pull_spatial,← Finset.mul_sum]
  change _ - r * _ = _
  ring

theorem dilate_heat_bound {W : Wave D I Q 2} (hw : CompactBounds (k+1) B δ W)
    (hB : 0 ≤ B) (hR : 1 ≤ R) (hr : 0 ≤ r) (hd : δ ∈ Ioc 0 1) (a t : ℝ) (x : Point 3) :
    JetBound k (fun s => (scalarHeat (pull a R (Smooth.const r) W.H)).val (s,x)) t
      (r*B*R^(k+1)*δ⁻¹^2) := by
  let F := fun t => (Osc.dt 3 W.H).val (t,x)
  let G := fun t => (scalarHeat W.H).val (t,x)
  have hs : ContDiff ℝ ∞ F := (regular _).comp (contDiff_id.prodMk contDiff_const)
  have hg : ContDiff ℝ ∞ G := (regular _).comp (contDiff_id.prodMk contDiff_const)
  have hm : 0 ≤ R-1 := sub_nonneg.mpr hR
  have ht (t) : JetBound k F t B := by
    have he : F = deriv (fun t => W.H.val (t,x)) :=
      funext fun t => (atTime_dt W.H t x).deriv.symm
    rw [he]
    exact (hw.slow t x).derivative
  have hf (t) := (jet_scale (ht t) hs hm).add ((hw.heat t x).lower (Nat.le_succ k))
    (hs.const_smul (R-1)).contDiffAt hg.contDiffAt
  rw [dilate_heat]
  refine (dilate_time ((hs.const_smul (R-1)).add hg) hf hR hr a t).mono ?_
  have hh := one_le_pow₀ ((one_le_inv₀ hd.1).mpr hd.2) (n := 2)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (add_le_add_left
    (le_mul_of_one_le_right (mul_nonneg hm hB) hh) _) (by positivity)) hr) ?_
  exact le_of_eq (by ring)

end NavierStokes.Three
