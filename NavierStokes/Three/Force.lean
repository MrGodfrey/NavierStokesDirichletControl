module

public import NavierStokes.Three.Data
import Mathlib.Tactic.Ring

/-! Exact evaluation of both modulated heat terms and the leading velocity. -/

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

theorem factor_eval (ν θ t : ℝ) (x : Point 3) :
    ev (t,x) (factor ν θ) = cos (ν*t+θ) := rfl

theorem factor_time (ν θ t : ℝ) (x : Point 3) :
    ev (t,x) (Osc.dt 3 (factor ν θ)) = -(ν * sin (ν*t+θ)) := by
  have h := atTime_dt (factor ν θ) t x
  simp only [atTime,factor_eval] at h
  exact h.unique ((((hasDerivAt_id' t).const_mul ν).add_const θ).cos.congr_deriv (by ring))

theorem factor_space (ν θ : ℝ) (i : Fin 3) :
    (spatialAxes 3).d i (factor ν θ) = 0 := by
  apply Smooth.ext
  rintro ⟨t,x⟩
  rw [← atTime_deriv]
  have h : atTime (factor ν θ) t = fun _ => cos (ν*t+θ) := rfl
  rw [h,map_zero]
  simp

theorem factor_heat (ν θ : ℝ) (g : Smooth (SpaceTime 3)) :
    scalarHeat (factor ν θ * g) = Osc.dt 3 (factor ν θ) * g + factor ν θ * scalarHeat g := by
  simp only [scalarHeat,Osc.dt,D_mul,Axes.d_mul,factor_space,zero_mul,zero_add,mul_sub,Finset.mul_sum]
  ring

namespace Exterior

variable (M : Exterior D Q ι) (T : D.TubeWidth) (α : ι → Smooth ℝ) (δ : ℝ)
    {I : Set ℝ} (l : J → ℕ) (W : J → Wave D I Q 2)

def part : Index ι J → Smooth (SpaceTime 3)
  | .inl i => M.amplitude α i
  | .inr j => (W j).H

variable [Fintype ι] [Fintype J]

theorem control_eq (F : Smooth (SpaceTime 3)) :
    M.control α δ l W F = F +
    scalarHeat (∑ i, factor (rate M.n l δ i) (offset i) * M.part α W i) := by
  rw [control,exteriorInput,injected,oscillate,add_assoc,Fintype.sum_sum_type]
  have he (j : J) : factor (rate M.n l δ (.inr j)) (offset (.inr j : Index ι J)) =
      (pulseFactor l (δ^4) j : Smooth (SpaceTime 3)) := by
    apply Smooth.ext
    rintro ⟨t,x⟩
    rw [factor_eval,pulse_eval]
    simp [offset,rate,freq]
  have hi (i : ι × Bool) : offset (.inl i : Index ι J) = phaseOffset i.2 := by
    rcases i with ⟨i,_|_⟩ <;> rfl
  simp only [he]
  simp only [hi,rate,part,scalarHeat,map_add,Finset.sum_add_distrib]
  abel

theorem control_at (F : Smooth (SpaceTime 3)) (t : ℝ) (x : Point 3) :
    atTime (M.control α δ l W F) t x = atTime F t x + ∑ i,
      (pulseAt (rate M.n l δ) offset i t * atTime (scalarHeat (M.part α W i)) t x -
        (rate M.n l δ i * sin (rate M.n l δ i*t+offset i)) * atTime (M.part α W i) t x) := by
  simp only [control_eq,heat_sum,factor_heat,atTime,map_sum,map_add,map_mul,factor_eval,factor_time]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pulseAt]
  ring

theorem load_image (F : Smooth (SpaceTime 3)) (t : ℝ) {P H : Index ι J → D.Path}
    (hp : ∀ i, ⇑(P i t) =ᵐ[D.bulk] pulse 2 (scalarHeat (M.part α W i)) t)
    (hh : ∀ i, ⇑(H i t) =ᵐ[D.bulk] pulse 2 (M.part α W i) t) :
    ⇑(loads (rate M.n l δ) offset P H t) =ᵐ[D.bulk] fun x =>
      atTime (M.control α δ l W F) t x • axis 2 - atTime F t x • axis 2 := by
  let c := fun i => pulseAt (rate M.n l δ) offset i t
  let s := fun i => rate M.n l δ i * sin (rate M.n l δ i*t+offset i)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • P i t - s i • H i t),
    ae_all_iff.mpr (fun i => Lp.coeFn_sub (c i • P i t) (s i • H i t)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (P i t)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (s i) (H i t)),
    ae_all_iff.mpr hp,ae_all_iff.mpr hh] with x h h₁ h₂ h₃ h₄ h₅
  refine h.trans ?_
  rw [Finset.sum_apply,control_at,add_smul,add_sub_cancel_left,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [h₁ i,Pi.sub_apply,h₂ i,h₃ i,Pi.smul_apply,Pi.smul_apply,h₄ i,h₅ i,sub_smul]
  simp only [Smoothing.pulse,c,s,mul_smul]

theorem mode_image (t : ℝ) {U : Index ι J → D.Path}
    (hu : ∀ i, ⇑(U i t) =ᵐ[D.bulk] M.profileField T α δ W i t) :
    ⇑(modes (rate M.n l δ) offset U t) =ᵐ[D.bulk]
      M.outer T α δ t + signal l W (δ^4) t := by
  let c := fun i => pulseAt (rate M.n l δ) offset i t
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => c i • U i t),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (U i t)),
    ae_all_iff.mpr hu,ae_restrict_mem D.isOpen.measurableSet] with x hx hs hv hD
  rw [Finset.sum_apply] at hx
  refine hx.trans ?_
  rw [Fintype.sum_sum_type,Pi.add_apply]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have hi : offset (.inl i : Index ι J) = phaseOffset i.2 := by
      rcases i with ⟨i,_|_⟩ <;> rfl
    rw [hs,Pi.smul_apply,hv]
    unfold c
    rw [pulseAt,hi,rate,profileField,
      ← M.base_eq T δ i (subset_closure hD)]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [hs,Pi.smul_apply,hv]
    unfold c
    rw [pulseAt,offset,add_zero,rate,profileField]
    change _ = Real.cos ((l i:ℝ)*(t/(δ^4)^2)) • (W i).A t x
    ring_nf
    simp

end Exterior

end NavierStokes.Three
