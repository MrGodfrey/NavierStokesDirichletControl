module

public import NavierStokes.Three.Harmonic
public import NavierStokes.Three.ExteriorForce
import Mathlib.Tactic.Ring

/-! Exact mean balance of the two-scale outer field tested against a velocity in V. -/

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

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (α : ι → Smooth ℝ) (δ : ℝ)
    {I : Set ℝ} (l : J → ℕ) (W : J → Wave D I Q 2)

def profileField : Index ι J → ℝ → Point 3 → Point 3
  | .inl i => fun t => (α i.1).val t • M.base T δ i
  | .inr j => (W j).A

theorem profile_smooth (i : Index ι J) : ContDiff ℝ ∞ (M.profileField T α δ W i).uncurry := by
  rcases i with i|j
  · exact ((α i.1).regular.comp contDiff_fst).smul ((M.base_smooth T δ i).comp contDiff_snd)
  · exact (W j).smooth

theorem profile_divFree (i : Index ι J) (t : ℝ) {u : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] M.profileField T α δ W i t) : D.DivFree u := by
  rcases i with i|j
  · exact M.base_divFree T δ i ((α i.1).val t) hu
  · exact wave_solenoidal (W j) t hu

theorem mean_profile (i : Index ι J) (t : ℝ) {u : D.Velocity}
    (hu : ⇑u =ᵐ[D.bulk] M.profileField T α δ W i t) (v : D.VGraph) :
    (∫ x, ⟪Domain.meanForce (M.profileField T α δ W i t) x,D.massInclusion v x⟫ ∂D.bulk) =
      -(stress v u u / 2) := by
  let V := M.profileField T α δ W i t
  have hs : ContDiff ℝ ∞ V :=
    (M.profile_smooth T α δ W i).comp ((contDiff_const (c := t)).prodMk (contDiff_id (E := Point 3)))
  have hp : ContDiff ℝ ∞ (fun x => ‖V x‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hs.inner ℝ hs
  have ha := bulk_pair_integrable (D := D) ((hs.continuous_fderiv (by simp)).clm_apply hs.continuous)
    (D.massInclusion v)
  have hb := bulk_pair_integrable (D := D) (grad_cont hp) (D.massInclusion v)
  change (∫ x, ⟪Domain.meanForce V x,D.massInclusion v x⟫ ∂D.bulk) = _
  simp only [Domain.meanForce_eq,inner_sub_left,real_inner_smul_left]
  rw [integral_sub (ha.const_mul (1/2)) (hb.const_mul (1/4)),integral_const_mul,
    integral_const_mul,no_pressure v hp,stress_smooth (.inr rfl) v hs hu
      (M.profile_divFree T α δ W i t hu)]
  ring

variable [Fintype ι] [Fintype J] {f g : Fin 3 → Smooth (SpaceTime 3)}
    {p F : Smooth (SpaceTime 3)} {E : Fin 3 → Smooth (SpaceTime 3)}

def Balance (f g : Fin 3 → Smooth (SpaceTime 3)) : Prop :=
  ∀ t x, assemble g t x = assemble f t x +
    ∑ i, ((α i).val t)^2 • M.mean T δ i x

theorem total_mean (he : M.Balance T α δ f g)
    (t : ℝ) {x : Point 3} (hx : x ∈ D.carrier) (p : Smooth (SpaceTime 3)) :
    assemble (corrected g W p) t x = assemble f t x +
      ∑ i, Domain.meanForce (M.profileField T α δ W i t) x + gradient (atTime p t) x := by
  have hmain (i : ι × Bool) : Domain.meanForce (M.profileField T α δ W (.inl i) t) x =
      ((α i.1).val t)^2 • (Domain.meanForce (M.A i) x +
        δ • Domain.crossForce (M.A i) (M.b T i) x) := by
    rw [profileField,meanForce_scale ((M.base_smooth T δ i).differentiable (by simp) x),
      M.base_mean T δ i hx]
  rw [corrected_eq g W p t hx,he t x,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [hmain,M.mean_eq T δ _ hx,Finset.smul_sum,smul_add,Finset.sum_add_distrib,add_assoc]
  rfl

theorem total_pair (he : M.Balance T α δ f g)
    (t : ℝ) (p : Smooth (SpaceTime 3)) {u : Index ι J → D.Velocity}
    (hu : ∀ i, ⇑(u i) =ᵐ[D.bulk] M.profileField T α δ W i t)
    {z : D.Velocity} (hz : ⇑z =ᵐ[D.bulk] fun x =>
      assemble (corrected g W p) t x - assemble f t x) (v : D.VGraph) :
    ⟪z,D.massInclusion v⟫ = -(∑ i, stress v (u i) (u i)/2) := by
  let V := M.profileField T α δ W
  have hi (i) : Integrable (fun x =>
      ⟪Domain.meanForce (V i t) x,D.massInclusion v x⟫) D.bulk := by
    have hs : ContDiff ℝ ∞ (V i t) :=
      (M.profile_smooth T α δ W i).comp ((contDiff_const (c := t)).prodMk (contDiff_id (E := Point 3)))
    exact bulk_pair_integrable ((contDiff_iff_contDiffAt.mpr fun x =>
      (contDiffAt_const (c := (1/2:ℝ))).smul
        (crossForce_smooth hs.contDiffAt hs.contDiffAt) : ContDiff ℝ ∞
        (fun y => (1/2:ℝ) • Domain.crossForce (V i t) (V i t) y)).continuous) _
  rw [L2.inner_def]
  have hpair : (fun x => ⟪z x,D.massInclusion v x⟫) =ᵐ[D.bulk] fun x =>
      (∑ i, ⟪Domain.meanForce (V i t) x,D.massInclusion v x⟫) +
      ⟪gradient (atTime p t) x,D.massInclusion v x⟫ := by
    filter_upwards [hz,ae_restrict_mem D.isOpen.measurableSet] with x hx h
    rw [hx,M.total_mean T α δ W he t h p,add_assoc,add_sub_cancel_left,inner_add_left,sum_inner]
  rw [integral_congr_ae hpair,integral_add (integrable_finsetSum _ fun i _ => hi i)
    (bulk_pair_integrable (D := D) (grad_cont (atTime_smooth p t)) _),
    no_pressure v (atTime_smooth p t),add_zero,integral_finsetSum _ (fun i _ => hi i),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => M.mean_profile T α δ W i t (hu i) v

end Exterior

end NavierStokes.Three
